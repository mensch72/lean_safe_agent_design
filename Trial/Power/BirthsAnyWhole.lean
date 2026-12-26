import Trial.Power.BirthsAnyKinds
import Trial.Power.BirthsWholeLists

/-!
# Births and deaths over time: metrics that look at whole lives, whatever one does at one moment

`Trial/Power/BirthsAnyLists.lean` treats metrics that see of each human only whether it lives now
and there. Here a metric may look at the whole life, that is, at the set of all situations in which
a human lives, past ones included, and its value may depend on the evaluation and on the place where
the powers are put together. `Trial/Power/BirthsWholeLists.lean` does this for sums over humans. Now
the way in which powers are put together at one moment is again left open: let `Φ₁` be any metric of
groups. The metric for whole lives (`WholeOf`) is `Φ₁` where everybody always lives, and a common
gain counts in full in it.

**Each axiom over time is an identity at one moment** (`s` is the evaluation, `u` the place, `A` the
set of situations in which a human lives):

| Axiom | what it asks | theorem |
|---|---|---|
| reach | for given `s` and `u` only `s ∈ A` and `u ∈ A` matter | `whole_reach_moment` |
| absent | who lives neither in `s` nor in `u` changes nothing | `whole_absent_moment` |
| absent, unborn | who does not live in `s` changes nothing | `whole_unborn_moment` |
| death | who lives in `s` counts as if it always lived | `whole_death_moment` |
| own values | the evaluation does not matter | `whole_own_moment` |

**So the lists leave the same rules as for sums**, each with `Φ₁` in place of the sum:

| Axioms over time | leave exactly | theorem |
|---|---|---|
| reach, death, own values | `Φ₁` of everybody | `any_whole_all_iff` |
| reach, absent, own values | `Φ₁` of who lives there | `any_whole_there_iff` |
| absent, unborn, death | `Φ₁` of who lives now | `any_whole_now_iff` |
| absent, death, own values | nothing: they contradict each other | `any_not_whole` |
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {S : Type}

/-! ### Populations for a given group -/

/-- the population of a group, each player with the same power everywhere.

* `S`: the situations (implicit)
* `g`: the group, each player with the set of situations in which it lives

The result is a population of lives. -/
def wholeStill (g : Multiset ((S → Prop) × ℝ × ℝ)) : Population (Life S) :=
  g.map fun q => (q.2.1, ⟨fun _ => q.2.2, q.1⟩)

open Classical in
/-- the population of a group, with one common power in a certain situation.

* `S`: the situations (implicit)
* `s`, `y`: the situation, and the power that everybody has there
* `g`: the group; elsewhere each player has its power in this group

The result is a population of lives. -/
noncomputable def wholePop (s : S) (y : ℝ) (g : Multiset ((S → Prop) × ℝ × ℝ)) :
    Population (Life S) :=
  g.map fun q => (q.2.1, ⟨fun v => if v = s then y else q.2.2, q.1⟩)

/-- a group in which everybody gets the same power.

* `S`: the situations (implicit)
* `y`: the power
* `g`: the group

The result is a group; the lives and the numbers stay as they are. -/
def evenAt (y : ℝ) (g : Multiset ((S → Prop) × ℝ × ℝ)) : Multiset ((S → Prop) × ℝ × ℝ) :=
  g.map fun q => (q.1, q.2.1, y)

/-- the groups that a metric reads off these populations.

* `S`: the situations (implicit)
* `s`, `y`, `g`: as in `wholePop`

The result is the conjunction of three equations: the first population gives the group everywhere,
the second gives it outside `s`, and at `s` the group with equal powers. -/
theorem wholeGroup_pop (s : S) (y : ℝ) (g : Multiset ((S → Prop) × ℝ × ℝ)) :
    (∀ u, wholeGroup (wholeStill g) u = g) ∧ (∀ u, u ≠ s → wholeGroup (wholePop s y g) u = g) ∧
      wholeGroup (wholePop s y g) s = evenAt y g := by
  refine ⟨fun u => ?_, fun u hu => ?_, ?_⟩
  · rw [wholeGroup, wholeStill, Multiset.map_map]
    exact Multiset.map_id g
  · rw [wholeGroup, wholePop, Multiset.map_map]
    refine (Multiset.map_congr rfl fun q _ => ?_).trans (Multiset.map_id g)
    exact Prod.ext rfl (Prod.ext rfl (ite_eq_right hu))
  · rw [wholeGroup, wholePop, Multiset.map_map, evenAt]
    exact Multiset.map_congr rfl fun q _ => Prod.ext rfl (Prod.ext rfl (ite_eq_left rfl))

/-- these are populations for the axioms.

* `S`: the situations (implicit)
* `s`, `y`, `hy`: the situation and the common power, not negative (`y` implicit)
* `g`, `hg`: the group, in which somebody always lives (`g` implicit)

The result is the conjunction of the three conditions: for both populations, and that the group with
equal powers is one for the axioms at one moment. -/
theorem populated_pop (s : S) {y : ℝ} (hy : 0 ≤ y) {g : Multiset ((S → Prop) × ℝ × ℝ)}
    (hg : IsKindGroup (everywhere S) g) :
    Populated (wholeStill g) ∧ Populated (wholePop s y g) ∧
      IsKindGroup (everywhere S) (evenAt y g) := by
  classical
  obtain ⟨r, hr, hk⟩ := hg.some
  have hall : ∀ u, r.1 u := fun u => by rw [hk]; trivial
  refine ⟨⟨⟨fun q hq => ?_, _, Multiset.mem_map_of_mem _ hr, hall⟩, fun q hq u => ?_⟩,
    ⟨⟨fun q hq => ?_, _, Multiset.mem_map_of_mem _ hr, hall⟩, fun q hq u => ?_⟩,
    ⟨⟨_, Multiset.mem_map_of_mem _ hr, hk⟩, fun q hq => ?_, fun q hq => ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
    exact hg.pos a ha
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
    exact hg.nonneg a ha
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
    exact hg.pos a ha
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
    show 0 ≤ ite _ _ _
    split_ifs
    · exact hy
    · exact hg.nonneg a ha
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
    exact hg.pos a ha
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
    exact hy

/-! ### What the two courses of events tell -/

section Tell

variable [Nontrivial S] {p : LongPar} {Φ : WholePower}

/-- **Where nothing happens, the value tells the present power.**

* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `p`, `Φ`: the parameters and the power of groups (implicit)
* `s`: the situation (implicit)
* `g`, `g'`: two groups (implicit)
* `h`: their populations have the same long-term powerlessness

The result is that the groups have the same power at `s`. -/
theorem still_tells {s : S} {g g' : Multiset ((S → Prop) × ℝ × ℝ)}
    (h : wholeAt stays p Φ (wholeStill g) s = wholeAt stays p Φ (wholeStill g') s) :
    Φ S s s g = Φ S s s g' := by
  rw [wholeAt, wholeFrom, wholeAt, wholeFrom, longLow_edge trivial, longLow_edge trivial,
    (wholeGroup_pop s 0 g).1, (wholeGroup_pop s 0 g').1] at h
  exact lowOf_inj p.η_pos.ne' (mul_left_cancel₀ p.κ_pos.ne' h)

/-- **With one step, the value tells the power after it**, if the present powers agree.

* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `p`, `Φ`: the parameters and the power of groups (implicit)
* `s`, `u`, `hsu`: two different situations (`s`, `u` implicit)
* `g`, `g'`: two groups (implicit)
* `y`, `y'`: the common powers at `s` (implicit)
* `h0`: with them, the groups have the same power at `s`
* `h1`: the populations have the same long-term powerlessness at `s`

The result is that the groups have the same power at `u`, as seen from `s`. -/
theorem step_tells {s u : S} (hsu : s ≠ u) {g g' : Multiset ((S → Prop) × ℝ × ℝ)} {y y' : ℝ}
    (h0 : Φ S s s (evenAt y g) = Φ S s s (evenAt y' g'))
    (h1 : wholeAt (oneStep hsu) p Φ (wholePop s y g) s =
      wholeAt (oneStep hsu) p Φ (wholePop s y' g') s) : Φ S s u g = Φ S s u g' := by
  rw [wholeAt, wholeFrom, wholeAt, wholeFrom, oneStep_value, oneStep_value,
    (wholeGroup_pop s y g).2.2, (wholeGroup_pop s y' g').2.2, h0, add_right_inj,
    (wholeGroup_pop s y g).2.1 u hsu.symm, (wholeGroup_pop s y' g').2.1 u hsu.symm] at h1
  exact lowOf_inj p.η_pos.ne' (mul_left_cancel₀ (step_pos p).2.ne' h1)

/-- a further player, in the group and in its populations.

* `S`: the situations (implicit)
* `A`, `ω`, `x`: the situations in which the player lives, its number of humans and its power
* `s`, `y`: as in `wholePop`
* `g`: the group

The result is the conjunction of three equations. -/
theorem pop_cons {S : Type} (A : S → Prop) (ω x : ℝ) (s : S) (y : ℝ)
    (g : Multiset ((S → Prop) × ℝ × ℝ)) :
    wholeStill ((A, ω, x) ::ₘ g) = (ω, ⟨fun _ => x, A⟩) ::ₘ wholeStill g ∧
    (∃ z : S → ℝ, (0 ≤ x → 0 ≤ y → ∀ v, 0 ≤ z v) ∧ ∀ B : S → Prop,
      wholePop s y ((B, ω, x) ::ₘ g) = (ω, ⟨z, B⟩) ::ₘ wholePop s y g) ∧
    evenAt y ((A, ω, x) ::ₘ g) = (A, ω, y) ::ₘ evenAt y g := by
  classical
  refine ⟨Multiset.map_cons _ _ _, ⟨fun v => if v = s then y else x, fun hx hy v => ?_,
    fun B => Multiset.map_cons _ _ _⟩, Multiset.map_cons _ _ _⟩
  show 0 ≤ ite _ _ _
  split_ifs
  · exact hy
  · exact hx

end Tell

/-! ### Each axiom over time is an identity at one moment -/

/-- **A metric for whole lives that is a given metric where everybody always lives**, and in which a
common gain counts in full.

* `Φ₁`: a metric of one moment
* `Φ`: a power of groups that may look at whole lives

The result is a proposition, the conjunction of the fields. -/
structure WholeOf (Φ₁ : Multiset (ℝ × ℝ) → ℝ) (Φ : WholePower) : Prop where
  /-- if everybody gains `c`, the power gains `c` -/
  gain : ∀ (S : Type) [Nontrivial S] (s u : S), CommonGain (everywhere S) (Φ S s u)
  /-- if everybody always lives, it is the given metric -/
  living : ∀ (S : Type) [Nontrivial S] (s u : S) (m : Multiset (ℝ × ℝ)), IsProfile m →
    atOnce (everywhere S) (Φ S s u) m = Φ₁ m

/-- **Reach**: only what can still come about matters, exactly if for each evaluation `s` and each
place `u` the metric reads of a life only whether it is lived in `s` and whether in `u`.

* `p`: the parameters over time
* `Φ`: the power of groups

The result is the equivalence. -/
theorem whole_reach_moment (p : LongPar) (Φ : WholePower) :
    AxiomWholeReach p Φ ↔ ∀ (S : Type) [Nontrivial S] (s u : S) (A A' : S → Prop),
      (A s ↔ A' s) → (A u ↔ A' u) → SameKind (everywhere S) (Φ S s u) A A' := by
  constructor
  · intro hA S _ s u A A' hs hu
    have h0 : ∀ B B' : S → Prop, (B s ↔ B' s) → SameKind (everywhere S) (Φ S s s) B B' :=
      fun B B' hB ω x g hω hx hg => by
        have hm := (populated_pop s le_rfl hg).1
        have e := hA S stays (wholeStill g) ω ⟨fun _ => x, B⟩ ⟨fun _ => x, B'⟩ s hω hm
          (fun _ => hx) (fun _ => hx) fun v hv => by rw [stays_reach hv]; exact ⟨rfl, hB⟩
        rw [← (pop_cons B ω x s 0 g).1, ← (pop_cons B' ω x s 0 g).1] at e
        exact still_tells e
    rcases eq_or_ne s u with rfl | hsu
    · exact h0 A A' hs
    · intro ω x g hω hx hg
      obtain ⟨-, hm, hg0⟩ := populated_pop s le_rfl hg
      obtain ⟨z, hz, hB⟩ := (pop_cons A ω x s 0 g).2.1
      have e := hA S (oneStep hsu) _ ω ⟨z, A⟩ ⟨z, A'⟩ s hω hm (hz hx le_rfl) (hz hx le_rfl)
        fun v hv => by
          rcases oneStep_reach hsu hv with rfl | rfl
          · exact ⟨rfl, hs⟩
          · exact ⟨rfl, hu⟩
      rw [← hB, ← hB] at e
      refine step_tells hsu ?_ e
      rw [(pop_cons A ω x s 0 g).2.2, (pop_cons A' ω x s 0 g).2.2]
      exact h0 A A' hs ω 0 _ hω le_rfl hg0
  · intro h S _ F m ω l l' s hω hm hl _ hag
    refine longLow_congr p s fun v hv => congrArg (lowOf p.η) ?_
    rw [wholeGroup, wholeGroup, Multiset.map_cons, Multiset.map_cons, ← (hag v hv).1]
    exact h S s v l.alive l'.alive (hag s .refl).2 (hag v hv).2 ω (l.power v) _ hω (hl v)
      (hm.whole v)

/-- **Absent**: who lives in no situation from now on changes nothing, exactly if a player who lives
neither in the situation of the evaluation nor where the powers are put together changes nothing.

* `p`: the parameters over time
* `Φ`: the power of groups

The result is the equivalence. -/
theorem whole_absent_moment (p : LongPar) (Φ : WholePower) :
    AxiomWholeAbsent p Φ ↔ ∀ (S : Type) [Nontrivial S] (s u : S) (A : S → Prop),
      ¬ A s → ¬ A u → CountsNot (everywhere S) (Φ S s u) A := by
  constructor
  · intro hA S _ s u A hs hu
    have h0 : CountsNot (everywhere S) (Φ S s s) A := fun ω x g hω hx hg => by
      have hm := (populated_pop s le_rfl hg).1
      have e := hA S stays (wholeStill g) ω ⟨fun _ => x, A⟩ s hω hm (fun _ => hx) fun v hv => by
        rw [stays_reach hv]; exact hs
      rw [← (pop_cons A ω x s 0 g).1] at e
      exact still_tells e
    rcases eq_or_ne s u with rfl | hsu
    · exact h0
    · intro ω x g hω hx hg
      obtain ⟨-, hm, hg0⟩ := populated_pop s le_rfl hg
      obtain ⟨z, hz, hB⟩ := (pop_cons A ω x s 0 g).2.1
      have e := hA S (oneStep hsu) _ ω ⟨z, A⟩ s hω hm (hz hx le_rfl) fun v hv => by
        rcases oneStep_reach hsu hv with rfl | rfl
        · exact hs
        · exact hu
      rw [← hB] at e
      refine step_tells hsu ?_ e
      rw [(pop_cons A ω x s 0 g).2.2]
      exact h0 ω 0 _ hω le_rfl hg0
  · intro h S _ F m ω l s hω hm hl hd
    refine longLow_congr p s fun v hv => congrArg (lowOf p.η) ?_
    rw [wholeGroup, Multiset.map_cons]
    exact h S s v l.alive (hd s .refl) (hd v hv) ω (l.power v) _ hω (hl v) (hm.whole v)

/-- **Absent and unborn**: neither who lives in no situation from now on, nor who is still to be
born, changes anything, exactly if a player who does not live in the situation of the evaluation
changes nothing.

* `p`: the parameters over time
* `Φ`: the power of groups

The result is the equivalence. -/
theorem whole_unborn_moment (p : LongPar) (Φ : WholePower) :
    AxiomWholeAbsent p Φ ∧ AxiomWholeUnborn p Φ ↔
      ∀ (S : Type) [Nontrivial S] (s u : S) (A : S → Prop),
        ¬ A s → CountsNot (everywhere S) (Φ S s u) A := by
  constructor
  · rintro ⟨h1, h2⟩ S _ s u A hs
    have ha := (whole_absent_moment p Φ).1 h1
    by_cases hu : A u
    · have hsu : s ≠ u := fun h => hs (h ▸ hu)
      intro ω x g hω hx hg
      obtain ⟨-, hm, hg0⟩ := populated_pop s le_rfl hg
      obtain ⟨z, hz, hB⟩ := (pop_cons A ω x s 0 g).2.1
      have e := h2 S (oneStep hsu) _ ω ⟨z, A⟩ s hω hm (hz hx le_rfl) hs
        ⟨u, .single ((oneStep_moves hsu).2 ⟨rfl, rfl⟩), hu⟩
      rw [← hB] at e
      refine step_tells hsu ?_ e
      rw [(pop_cons A ω x s 0 g).2.2]
      exact ha S s s A hs hs ω 0 _ hω le_rfl hg0
    · exact ha S s u A hs hu
  · intro h
    refine ⟨(whole_absent_moment p Φ).2 fun S _ s u A hs _ => h S s u A hs, ?_⟩
    intro S _ F m ω l s hω hm hl hs _
    refine longLow_congr p s fun v _ => congrArg (lowOf p.η) ?_
    rw [wholeGroup, Multiset.map_cons]
    exact h S s v l.alive hs ω (l.power v) _ hω (hl v) (hm.whole v)

/-- **Death**: an earlier death of somebody who lives now changes nothing now, exactly if a player
who lives in the situation of the evaluation counts as if it always lived.

* `p`: the parameters over time
* `Φ`: the power of groups

The result is the equivalence. -/
theorem whole_death_moment (p : LongPar) (Φ : WholePower) :
    AxiomWholeDeathNow p Φ ↔ ∀ (S : Type) [Nontrivial S] (s u : S) (A : S → Prop),
      A s → SameKind (everywhere S) (Φ S s u) A (everywhere S) := by
  constructor
  · intro hA S _ s u A hs
    have hshort : ∀ (F : Flow S) (z : S → ℝ), (∀ v w, F.Moves v w → v = s) →
        Shorter F ⟨z, everywhere S⟩ ⟨z, A⟩ (fun v => ¬ A v) s := fun F z hF =>
      { closed := fun v w hv hw => absurd (hF v w hw ▸ hs) hv
        lived := ⟨s, trivial, not_not_intro hs⟩
        power := rfl
        alive := fun v => ⟨fun h => ⟨trivial, not_not_intro h⟩, fun h => not_not.1 h.2⟩
        before := not_not_intro hs }
    have h0 : ∀ B : S → Prop, B = A → SameKind (everywhere S) (Φ S s s) B (everywhere S) :=
      fun B hB ω x g hω hx hg => by
        subst hB
        have hm := (populated_pop s le_rfl hg).1
        have e := hA S stays (wholeStill g) ω _ _ _ s hω hm (fun _ => hx)
          (hshort stays (fun _ => x) fun v w hw => absurd trivial hw.1) trivial
        rw [← (pop_cons B ω x s 0 g).1, ← (pop_cons (everywhere S) ω x s 0 g).1] at e
        exact still_tells e
    rcases eq_or_ne s u with rfl | hsu
    · exact h0 A rfl
    · intro ω x g hω hx hg
      obtain ⟨-, hm, hg0⟩ := populated_pop s le_rfl hg
      obtain ⟨z, hz, hB⟩ := (pop_cons A ω x s 0 g).2.1
      have e := hA S (oneStep hsu) _ ω _ _ _ s hω hm (hz hx le_rfl)
        (hshort (oneStep hsu) z fun v w hw => ((oneStep_moves hsu).1 hw).1) trivial
      rw [← hB, ← hB] at e
      refine step_tells hsu ?_ e
      rw [(pop_cons A ω x s 0 g).2.2, (pop_cons (everywhere S) ω x s 0 g).2.2]
      exact h0 A rfl ω 0 _ hω le_rfl hg0
  · intro h S _ F m ω l l' D s hω hm hl hs hls
    refine longLow_congr p s fun v _ => congrArg (lowOf p.η) ?_
    rw [wholeGroup, wholeGroup, Multiset.map_cons, Multiset.map_cons, hs.power]
    exact (h S s v l'.alive ((hs.alive s).2 ⟨hls, hs.before⟩)).trans (h S s v l.alive hls).symm
      ω (l.power v) _ hω (hl v) (hm.whole v)

/-- **Own values**: the metric's own values in the next situations suffice, exactly if the power of
a group does not depend on the evaluation.

* `p`: the parameters over time
* `Φ₁`, `Φ`, `hΦ`: a metric of one moment, and one for whole lives that extends it (`Φ₁`, `Φ`
  implicit)

The result is the equivalence. -/
theorem whole_own_moment (p : LongPar) {Φ₁ : Multiset (ℝ × ℝ) → ℝ} {Φ : WholePower}
    (hΦ : WholeOf Φ₁ Φ) : AxiomWholeOwn p Φ ↔ ∀ (S : Type) [Nontrivial S] (s u : S)
      (g : Multiset ((S → Prop) × ℝ × ℝ)), IsKindGroup (everywhere S) g →
        Φ S s u g = Φ S u u g := by
  constructor
  · intro hA S _ s u g hg
    rcases eq_or_ne s u with rfl | hsu
    · rfl
    -- one human who always lives, as a measure
    have h1 : IsProfile ({(1, 0)} : Multiset (ℝ × ℝ)) := isProfile_one one_pos le_rfl
    have hr := isKindGroup_ofKind (everywhere S) h1
    have er : Φ S s u (ofKind (everywhere S) {(1, 0)}) =
        Φ S u u (ofKind (everywhere S) {(1, 0)}) :=
      (hΦ.living S s u _ h1).trans (hΦ.living S u u _ h1).symm
    generalize ofKind (everywhere S) {(1, 0)} = r at hr er
    obtain ⟨t, t', ht, ht', et⟩ := exists_gains (Φ S u u g) (Φ S u u r)
    have hg1 := isKindGroup_raiseAll ht hg
    have hr1 := isKindGroup_raiseAll ht' hr
    -- powers at `s` with which the present powers agree
    have hy : ∃ y y' : ℝ, 0 ≤ y ∧ 0 ≤ y' ∧
        Φ S s s (evenAt y (raiseAll t g)) = Φ S s s (evenAt y' (raiseAll t' r)) := by
      have hev : ∀ (y : ℝ) (g : Multiset ((S → Prop) × ℝ × ℝ)),
          evenAt y g = raiseAll y (evenAt 0 g) := fun y g => by
        rw [evenAt, evenAt, raiseAll, Multiset.map_map]
        refine Multiset.map_congr rfl fun q _ => ?_
        rw [Function.comp_apply, zero_add]
      have k1 := (populated_pop s le_rfl hg1).2.2
      have k2 := (populated_pop s le_rfl hr1).2.2
      generalize raiseAll t g = a at k1
      generalize raiseAll t' r = b at k2
      obtain ⟨y, y', hy, hy', e⟩ := exists_gains (Φ S s s (evenAt 0 a)) (Φ S s s (evenAt 0 b))
      exact ⟨y, y', hy, hy', by
        rw [hev y a, hev y' b, hΦ.gain S s s y _ hy k1, hΦ.gain S s s y' _ hy' k2, e]⟩
    obtain ⟨y, y', hy0, hy0', hpres⟩ := hy
    have hm := (populated_pop s hy0 hg1).2.1
    have hm' := (populated_pop s hy0' hr1).2.1
    have hmove : (oneStep hsu).Moves s u := (oneStep_moves hsu).2 ⟨rfl, rfl⟩
    have hedge : (oneStep hsu).edge u := by
      by_contra he
      exact hsu ((oneStep_moves hsu).1 (path_moves.2 ⟨he, rfl⟩)).1.symm
    have h2 : wholeAt (oneStep hsu) p Φ (wholePop s y (raiseAll t g)) u =
        wholeAt (oneStep hsu) p Φ (wholePop s y' (raiseAll t' r)) u := by
      rw [wholeAt, wholeFrom, wholeAt, wholeFrom, longLow_edge hedge, longLow_edge hedge,
        (wholeGroup_pop s y _).2.1 u hsu.symm, (wholeGroup_pop s y' _).2.1 u hsu.symm,
        hΦ.gain S u u t _ ht hg, hΦ.gain S u u t' _ ht' hr, et]
    have e := hA S (oneStep hsu) _ _ s hm hm' hmove.1
      (by rw [(wholeGroup_pop s y _).2.2, (wholeGroup_pop s y' _).2.2, hpres]) fun v hv => by
        rw [((oneStep_moves hsu).1 hv).2]; exact h2
    have e2 := step_tells hsu hpres e
    rw [hΦ.gain S s u t _ ht hg, hΦ.gain S s u t' _ ht' hr, er] at e2
    linarith
  · intro h S _ F m m' s hm hm' he hs hn
    have hfree : ∀ {m : Population (Life S)}, Populated m → ∀ u : S,
        wholeFrom F p Φ m s u = wholeAt F p Φ m u := fun {m} hm u =>
      longLow_congr p u fun x _ => congrArg (lowOf p.η)
        ((h S s x _ (hm.whole x)).trans (h S u x _ (hm.whole x)).symm)
    have hstep : ∀ m : Population (Life S), wholeFrom F p Φ m s s =
        Meas.expect (F.next s) fun a => p.κ * (1 - expFactor p.r a.1) *
          lowOf p.η (Φ S s s (wholeGroup m s)) + expFactor p.r a.1 * wholeFrom F p Φ m s a.2 :=
      fun m => longLow_step he
    rw [wholeAt, wholeAt, hstep, hstep, hs]
    refine Meas.expect_congr fun a ha => ?_
    rw [hfree hm, hfree hm', hn a.2 ⟨he, a.1, ha⟩]

/-! ### The lists -/

open Classical in
/-- **A rule on who is counted, with a given metric of one moment.**

* `w`: who counts, by life, evaluation and place
* `Φ₁`: the metric of one moment
* `Φ`: the power of groups that may look at whole lives

The result is a proposition: the power is the given metric, applied to those who count. -/
def CountsWho (w : Who) (Φ₁ : Multiset (ℝ × ℝ) → ℝ) (Φ : WholePower) : Prop :=
  ∀ (S : Type) [Nontrivial S] (s u : S) (g : Multiset ((S → Prop) × ℝ × ℝ)),
    IsKindGroup (everywhere S) g → Φ S s u g = Φ₁ (countedOf (fun A => decide (w S s u A)) g)

/-- **Who counts, life by life.**

* `w`, `hw`: who counts; who always lives does (`w` implicit)
* `Φ₁`, `Φ`, `hΦ`: a metric of one moment, and one for whole lives that extends it (`Φ₁`, `Φ`
  implicit)

The result is the equivalence: only those of `w` count, exactly if each of them counts as if it
always lived, and each of the others changes nothing. -/
theorem countsWho_iff {w : Who} (hw : ∀ (S : Type) (s u : S), w S s u (everywhere S))
    {Φ₁ : Multiset (ℝ × ℝ) → ℝ} {Φ : WholePower} (hΦ : WholeOf Φ₁ Φ) :
    CountsWho w Φ₁ Φ ↔ ∀ (S : Type) [Nontrivial S] (s u : S) (A : S → Prop),
      (w S s u A → SameKind (everywhere S) (Φ S s u) A (everywhere S)) ∧
        (¬ w S s u A → CountsNot (everywhere S) (Φ S s u) A) := by
  classical
  have key : ∀ (S : Type) [Nontrivial S] (s u : S),
      (∀ g, IsKindGroup (everywhere S) g →
        Φ S s u g = Φ₁ (countedOf (fun A => decide (w S s u A)) g)) ↔
      CountsOnly (everywhere S) (fun A => decide (w S s u A)) (Φ S s u) := fun S _ s u =>
    forall₂_congr fun g hg => by
      rw [hΦ.living S s u _ (isProfile_countedOf (w := fun A => decide (w S s u A))
        (k₀ := everywhere S) (decide_eq_true (hw S s u)) hg)]
  constructor
  · intro h S _ s u A
    have h1 : CountsOnly (everywhere S) (fun A => decide (w S s u A)) (Φ S s u) :=
      (key S s u).1 fun g hg => by
        refine (h S s u g hg).trans (congrArg Φ₁ ?_)
        exact congrArg (fun f => countedOf f g) (funext fun A => decide_eq_decide.2 Iff.rfl)
    have h2 := (countsOnly_iff (w := fun A => decide (w S s u A)) (k₀ := everywhere S)
      (decide_eq_true (hw S s u)) _).1 h1 A
    exact ⟨fun ha => h2.1 (decide_eq_true ha), fun ha => h2.2 (decide_eq_false ha)⟩
  · intro h S _ s u g hg
    have h1 : CountsOnly (everywhere S) (fun A => decide (w S s u A)) (Φ S s u) :=
      (countsOnly_iff (w := fun A => decide (w S s u A)) (k₀ := everywhere S)
        (decide_eq_true (hw S s u)) _).2 fun A =>
        ⟨fun ha => (h S s u A).1 (of_decide_eq_true ha),
          fun ha => (h S s u A).2 (of_decide_eq_false ha)⟩
    refine ((key S s u).2 h1 g hg).trans (congrArg Φ₁ ?_)
    exact congrArg (fun f => countedOf f g) (funext fun A => decide_eq_decide.2 Iff.rfl)

section Lists

variable (p : LongPar) {Φ₁ : Multiset (ℝ × ℝ) → ℝ} {Φ : WholePower}

/-- **Reach, death and own values leave: everybody counts.**

* `p`: the parameters over time
* `Φ₁`, `Φ`, `hΦ`: a metric of one moment, and one for whole lives that extends it (`Φ₁`, `Φ`
  implicit)

The result is the equivalence. -/
theorem any_whole_all_iff (hΦ : WholeOf Φ₁ Φ) :
    AxiomWholeReach p Φ ∧ AxiomWholeDeathNow p Φ ∧ AxiomWholeOwn p Φ ↔
      CountsWho whoAll Φ₁ Φ := by
  rw [whole_reach_moment, whole_death_moment, whole_own_moment p hΦ,
    countsWho_iff (fun _ _ _ => trivial) hΦ]
  constructor
  · rintro ⟨hr, hd, ho⟩ S _ s u A
    refine ⟨fun _ => ?_, fun h => absurd trivial h⟩
    -- at the place `u` all evaluations give the same
    have hmove : ∀ (v w : S) (B B' : S → Prop), SameKind (everywhere S) (Φ S v u) B B' →
        SameKind (everywhere S) (Φ S w u) B B' := fun v w B B' h ω x g hω hx hg => by
      have k := hg.cons (q := (B, ω, x)) hω hx
      have k' := hg.cons (q := (B', ω, x)) hω hx
      rw [ho S w u _ k, ho S w u _ k', ← ho S v u _ k, ← ho S v u _ k']
      exact h ω x g hω hx hg
    have hone : ∀ B : S → Prop, (∃ v, B v) → SameKind (everywhere S) (Φ S s u) B (everywhere S) :=
      fun B ⟨v, hv⟩ => hmove v s _ _ (hd S v u B hv)
    by_cases hA : ∃ v, A v
    · exact hone A hA
    · obtain ⟨v, hv⟩ := exists_ne u
      have hu : ¬ A u := fun h => hA ⟨u, h⟩
      exact (hmove u s _ _ (hr S u u A (fun x => x = v) (iff_of_false hu hv.symm)
        (iff_of_false hu hv.symm))).trans (hone _ ⟨v, rfl⟩)
  · intro h
    have hs : ∀ (S : Type) [Nontrivial S] (s u : S) (A A' : S → Prop),
        SameKind (everywhere S) (Φ S s u) A A' := fun S _ s u A A' =>
      ((h S s u A).1 trivial).trans ((h S s u A').1 trivial).symm
    refine ⟨fun S _ s u A A' _ _ => hs S s u A A', fun S _ s u A _ => hs S s u A _,
      fun S _ s u g hg => ?_⟩
    have hc := (countsWho_iff (w := whoAll) (fun _ _ _ => trivial) hΦ).2 h
    exact (hc S s u g hg).trans (hc S u u g hg).symm

/-- **Reach, absent and own values leave: who lives there counts.**

* `p`: the parameters over time
* `Φ₁`, `Φ`, `hΦ`: a metric of one moment, and one for whole lives that extends it (`Φ₁`, `Φ`
  implicit)

The result is the equivalence. -/
theorem any_whole_there_iff (hΦ : WholeOf Φ₁ Φ) :
    AxiomWholeReach p Φ ∧ AxiomWholeAbsent p Φ ∧ AxiomWholeOwn p Φ ↔
      CountsWho whoThere Φ₁ Φ := by
  rw [whole_reach_moment, whole_absent_moment, whole_own_moment p hΦ,
    countsWho_iff (fun _ _ _ => trivial) hΦ]
  constructor
  · rintro ⟨hr, ha, ho⟩ S _ s u A
    refine ⟨fun hu ω x g hω hx hg => ?_, fun hu ω x g hω hx hg => ?_⟩
    · rw [ho S s u _ (hg.cons (q := (A, ω, x)) hω hx),
        ho S s u _ (hg.cons (q := (everywhere S, ω, x)) hω hx)]
      exact hr S u u A _ (iff_of_true hu trivial) (iff_of_true hu trivial) ω x g hω hx hg
    · rw [ho S s u _ (hg.cons (q := (A, ω, x)) hω hx), ho S s u _ hg]
      exact ha S u u A hu hu ω x g hω hx hg
  · intro h
    refine ⟨fun S _ s u A A' _ hu => ?_, fun S _ s u A _ hu => (h S s u A).2 hu,
      fun S _ s u g hg => ?_⟩
    · by_cases hA : A u
      · exact ((h S s u A).1 hA).trans ((h S s u A').1 (hu.1 hA)).symm
      · exact fun ω x g hω hx hg => ((h S s u A).2 hA ω x g hω hx hg).trans
          ((h S s u A').2 (fun hA' => hA (hu.2 hA')) ω x g hω hx hg).symm
    · have hc := (countsWho_iff (w := whoThere) (fun _ _ _ => trivial) hΦ).2 h
      exact (hc S s u g hg).trans (hc S u u g hg).symm

/-- **Absent, unborn and death leave: who lives now counts**, at all later places.

* `p`: the parameters over time
* `Φ₁`, `Φ`, `hΦ`: a metric of one moment, and one for whole lives that extends it (`Φ₁`, `Φ`
  implicit)

The result is the equivalence. -/
theorem any_whole_now_iff (hΦ : WholeOf Φ₁ Φ) :
    AxiomWholeAbsent p Φ ∧ AxiomWholeUnborn p Φ ∧ AxiomWholeDeathNow p Φ ↔
      CountsWho whoNow Φ₁ Φ := by
  rw [← and_assoc, whole_unborn_moment, whole_death_moment,
    countsWho_iff (fun _ _ _ => trivial) hΦ]
  exact ⟨fun h S _ s u A => ⟨h.2 S s u A, h.1 S s u A⟩,
    fun h => ⟨fun S _ s u A => (h S s u A).2, fun S _ s u A => (h S s u A).1⟩⟩

/-- **Absent, death and own values contradict each other**, for every metric that is a given one
where everybody always lives and in which a common gain counts in full.

* `p`: the parameters over time
* `Φ₁`, `Φ`, `hΦ`: a metric of one moment, and one for whole lives that extends it (`Φ₁`, `Φ`
  implicit)

The result is that not all three hold. The human to look at lives now and dies with the next step:
by *death* it counts there as if it always lived, by *absent* it changes nothing there in the
metric's own eyes. -/
theorem any_not_whole (hΦ : WholeOf Φ₁ Φ) :
    ¬ (AxiomWholeAbsent p Φ ∧ AxiomWholeDeathNow p Φ ∧ AxiomWholeOwn p Φ) := by
  rw [whole_absent_moment, whole_death_moment, whole_own_moment p hΦ]
  rintro ⟨ha, hd, ho⟩
  have h1 := hd Bool false true (fun x => x = false) rfl
  have h2 := ha Bool true true (fun x => x = false) (Ne.symm Bool.false_ne_true)
    (Ne.symm Bool.false_ne_true)
  refine not_countsNot (hΦ.gain Bool true true) fun ω x g hω hx hg => ?_
  rw [← ho Bool false true _ (hg.cons (q := (everywhere Bool, ω, x)) hω hx),
    ← h1 ω x g hω hx hg, ho Bool false true _ (hg.cons (q := (_, ω, x)) hω hx)]
  exact h2 ω x g hω hx hg

end Lists

end Births

end SafeAgents
