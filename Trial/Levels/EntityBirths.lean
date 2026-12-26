import Trial.Levels.EntityValue
import Trial.AxiomPool.GeneralBirths

/-!
# One player for a group whose members are born and die (trial, for review)

Plan task 6.6, second round. `EntityValue.lean` gives the value that one player needs if it stands
for several humans at one time (`oneValue`): the one with their mean powerlessness. Over time
members can be born and can die, and the metrics of `Trial/Power/BirthsTime.lean` differ in who is
counted. A life `l` with the number `N` **lives for** a group `m` (`LivesFor`) if it can take the
place of the group in the long-term powerlessness of every course of events, with all others.

* **`livesFor_iff`**: this is so exactly if in every situation, as seen from every evaluation, the
  life adds as much powerlessness as those of the group who are counted.
* **All players of the model are counted**, rule (A), the rule of the published note: the value over
  all members with the number of all members is right, whenever they live (`livesFor_all`). What is
  given to the unborn and to the dead enters there as the power of the others does.
  If all who are ever alive are counted, the same holds with these members (`livesFor_ever`).
* **Those alive where the sum is taken**, rule (B): the player is alive as long as some member is,
  and its power is the value of those alive plus `(1/ξ) log₂ (N/n(u))` for the number `n(u)` of
  those alive at `u` (`livesFor_there`, `groupLife_power`). No other life with this number will do
  (`there_unique`). `N` may be any positive number, but it is one number for all situations: births
  and deaths have to enter through the power.
* So under (B) the formula for one time is wrong as soon as births or deaths change a group:
  the value of those alive is right exactly if their number is always `N` (`value_alive_iff`), and
  the value over all members exactly if always all of them live or none (`value_all_iff`).
* **Those alive at the evaluation**, rule (C): one life for all evaluations exists only if it does
  not matter from where a situation is seen (`now_none`): a birth in the group excludes it.
* `birth_example`: the smallest case, two members of whom one is born.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `LivesFor`; technical: `edgeFlow`, `stepFlow`, `aliveAt`, `groupLife`; example `newborn`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Entity

variable {S : Type}

/-- **One life lives for a group**: it can take the place of the group in long-term powerlessness,
for every course of events, with all others, and in every situation of the evaluation.

* `S`: the situations (implicit)
* `p`: the parameters over time
* `w`: who is counted
* `m`: the group, with the number of humans and the life of each member
* `N`: the number of humans of the one player
* `l`: its life

The result is a proposition. -/
def LivesFor (p : LongPar) (w : CountRule) (m : Population (Life S)) (N : ℝ) (l : Life S) : Prop :=
  ∀ (F : Flow S) (n : Population (Life S)) (s : S),
    lowAt F p w ((N, l) ::ₘ n) s = lowAt F p w (m + n) s

/-! ### What has to agree -/

/-- the course of events in which nothing happens: the model says nothing beyond any situation.

* `S`: the situations

The result is a course of events. -/
def edgeFlow (S : Type) : Flow S where
  next _ := 0
  edge _ := True
  rank _ := 0
  prob _ h := absurd trivial h
  wait_nonneg _ h := absurd trivial h
  lower _ h := absurd trivial h

open Classical in
/-- the course of events with one step, after the time 1.

* `h`: `s ≠ u`
* `S`: the situations (implicit)
* `s`, `u`: from where to where, `h`: they differ

The result is a course of events. -/
noncomputable def stepFlow (s u : S) (h : s ≠ u) : Flow S where
  next _ := Meas.pure (1, u)
  edge x := x ≠ s
  rank x := if x = s then 1 else 0
  prob _ _ := Meas.isProb_pure _
  wait_nonneg _ _ m hm := by rw [eq_of_mem_support_pure hm]; exact zero_le_one
  lower x hx m hm := by
    rw [eq_of_mem_support_pure hm, ite_eq_left (not_not.1 hx), ite_eq_right h.symm]
    exact zero_lt_one

/-- **When one life lives for a group**: exactly if at every situation, as seen from every
evaluation, it adds as much powerlessness as the members who are counted.

* `l`: an element of `Births.Life S`
* `hm`, `hN`: `Lives.PosNumbers m`; `0 < N`
* `S`: the situations (implicit)
* `p`, `w`: the parameters and who is counted
* `m`: the group (implicit), `hm`: all numbers are positive
* `N`: the number of humans of the one player (implicit), `hN`: positive, `l`: its life

The result is the equivalence. -/
theorem livesFor_iff (p : LongPar) (w : CountRule) {m : Population (Life S)} (hm : PosNumbers m)
    {N : ℝ} (hN : 0 < N) (l : Life S) :
    LivesFor p w m N l ↔ ∀ s u, counted p w {(N, l)} s u = counted p w m s u := by
  have hl : PosNumbers {(N, l)} := fun q hq => by
    obtain rfl := Multiset.mem_singleton.1 hq
    exact hN
  have he : p.η / p.ξ ≠ 0 := (div_pos p.η_pos p.ξ_pos).ne'
  have inj : ∀ {s u : S}, present p w {(N, l)} s u = present p w m s u →
      counted p w {(N, l)} s u = counted p w m s u := fun {s u} h =>
    Real.rpow_left_injOn he (counted_nonneg p w hl s u) (counted_nonneg p w hm s u) h
  constructor
  · intro H
    have one : ∀ (F : Flow S) (s : S), lowAt F p w {(N, l)} s = lowAt F p w m s := fun F s => by
      have h := H F 0 s
      rwa [add_zero] at h
    have h0 : ∀ s, present p w {(N, l)} s s = present p w m s s := fun s => by
      have h := one (edgeFlow S) s
      rw [lowAt, lowAt, lowFrom, lowFrom, longLow_edge trivial, longLow_edge trivial] at h
      exact mul_left_cancel₀ p.κ_pos.ne' h
    intro s u
    by_cases hsu : s = u
    · exact hsu ▸ inj (h0 s)
    · refine inj ?_
      have hs : ¬ (stepFlow s u hsu).edge s := not_not.2 rfl
      have hu : (stepFlow s u hsu).edge u := fun e : u = s => hsu e.symm
      have h := one (stepFlow s u hsu) s
      rw [lowAt, lowAt, lowFrom, lowFrom, longLow_step hs, longLow_step hs] at h
      simp only [stepFlow, Meas.expect_pure] at h
      have e1 := longLow_edge (F := stepFlow s u hsu) (p := p) (y := present p w {(N, l)} s) hu
      have e2 := longLow_edge (F := stepFlow s u hsu) (p := p) (y := present p w m s) hu
      simp only [stepFlow] at e1 e2
      rw [e1, e2, h0 s] at h
      exact mul_left_cancel₀ p.κ_pos.ne' (mul_left_cancel₀ (Real.exp_pos _).ne'
        (add_left_cancel h))
  · intro H F n s
    refine longLow_congr p s fun u _ => congrArg (· ^ (p.η / p.ξ)) ?_
    rw [← Multiset.singleton_add, counted_add, counted_add, H]

/-! ### Who lives -/

open Classical in
/-- **Those of a group who are alive**, with their powers.

* `S`: the situations (implicit)
* `m`: the group
* `u`: the situation

The result is a population: the number of humans and the power there of each member alive. -/
noncomputable def aliveAt (m : Population (Life S)) (u : S) : Population ℝ :=
  (m.filter fun q => q.2.alive u).map fun q => (q.1, q.2.power u)

/-- under rule (B) the sum is that over those alive.

* `m`: an element of `Lives.Population (Births.Life S)`
* `S`: the situations (implicit)
* `p`: the parameters, `m`: the group
* `s`, `u`: the situation of the evaluation and that of the sum

The result is the equation. -/
theorem counted_there (p : LongPar) (m : Population (Life S)) (s u : S) :
    counted p countThere m s u = aggLow p.ξ (aliveAt m u) := by
  classical
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons q m ih =>
    by_cases h : q.2.alive u
    · refine ((counted_cons p countThere q.1 q.2 m s u).1 h).trans ?_
      rw [ih, aliveAt, aliveAt, Multiset.filter_cons_of_pos (p := fun q : ℝ × Life S =>
        q.2.alive u) m h, Multiset.map_cons, aggLow_cons]
    · refine ((counted_cons p countThere q.1 q.2 m s u).2 h).trans ?_
      rw [ih, aliveAt, aliveAt, Multiset.filter_cons_of_neg (p := fun q : ℝ × Life S =>
        q.2.alive u) m h]

/-- under rule (A) the sum is that over all members.

* `m`: an element of `Lives.Population (Births.Life S)`
* `S`: the situations (implicit)
* `p`: the parameters, `m`: the group
* `s`, `u`: the situation of the evaluation and that of the sum

The result is the equation. -/
theorem counted_all (p : LongPar) (m : Population (Life S)) (s u : S) :
    counted p countAll m s u = aggLow p.ξ (m.map fun q => (q.1, q.2.power u)) := by
  simp [counted, countAll, aggLow, Multiset.map_map]

/-- the numbers of those alive are positive.

* `hm`: `Lives.PosNumbers m`
* `S`: the situations (implicit)
* `m`: the group (implicit), `hm`: all numbers are positive
* `u`: the situation

The result is `PosNumbers`. -/
theorem aliveAt_pos {m : Population (Life S)} (hm : PosNumbers m) (u : S) :
    PosNumbers (aliveAt m u) := fun q hq => by
  classical
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
  exact hm r (Multiset.mem_of_mem_filter hr)

/-- **The one life of a group under rule (B).**

* `S`: the situations (implicit)
* `ξ`: the exponent over humans
* `N`: the number of humans of the one player
* `m`: the group

The result is a life: its powerlessness in a situation is that of those alive there, shared among
`N`, and it lives as long as some member does. -/
noncomputable def groupLife (ξ N : ℝ) (m : Population (Life S)) : Life S :=
  ⟨fun u => levelL ξ (aggLow ξ (aliveAt m u) / N), fun u => aliveAt m u ≠ 0⟩

/-- what one player adds under rule (B).

* `N`: a number
* `l`: an element of `Births.Life S`
* `S`: the situations (implicit)
* `p`: the parameters, `N`: the number of humans, `l`: the life
* `s`, `u`: the situation of the evaluation and that of the sum

The result is the pair of the two cases: it is alive there, or it is not. -/
theorem counted_one (p : LongPar) (N : ℝ) (l : Life S) (s u : S) :
    (l.alive u → counted p countThere {(N, l)} s u = N * lowOf p.ξ (l.power u)) ∧
      (¬ l.alive u → counted p countThere {(N, l)} s u = 0) := by
  have h := counted_cons p countThere N l 0 s u
  exact ⟨fun a => (h.1 a).trans (add_zero _), fun a => h.2 a⟩

/-- **The right input under rule (B)**, for a group whose members are born and die at any time.

* `hm`, `hN`: `Lives.PosNumbers m`; `0 < N`
* `S`: the situations (implicit)
* `p`: the parameters
* `m`: the group (implicit), `hm`: all numbers are positive
* `N`: the number of humans of the one player (implicit), `hN`: positive

The result: `groupLife` lives for the group. -/
theorem livesFor_there (p : LongPar) {m : Population (Life S)} (hm : PosNumbers m) {N : ℝ}
    (hN : 0 < N) : LivesFor p countThere m N (groupLife p.ξ N m) := by
  refine (livesFor_iff p _ hm hN _).2 fun s u => ?_
  rw [counted_there p m s u]
  by_cases h : aliveAt m u = 0
  · rw [(counted_one p N _ s u).2 (not_not.2 h), h]
    rfl
  · rw [(counted_one p N _ s u).1 h]
    refine (congrArg (N * ·) (lowOf_levelL p.ξ_pos.ne'
      (div_pos (aggLow_pos p.ξ h (aliveAt_pos hm u)) hN))).trans ?_
    exact mul_div_cancel₀ _ hN.ne'

/-- **Its power**: the value of those alive, plus a term for how many of them there are.

* `hm`, `hN`, `h`: `Lives.PosNumbers m`; `0 < N`; `Entity.aliveAt m u ≠ 0`
* `S`: the situations (implicit)
* `ξ`: the exponent over humans
* `m`: the group (implicit), `hm`: all numbers are positive
* `N`: the number of humans of the one player (implicit), `hN`: positive
* `u`: a situation (implicit), `h`: some member is alive there

The result is the equation. -/
theorem groupLife_power (ξ : ℝ) {m : Population (Life S)} (hm : PosNumbers m) {N : ℝ}
    (hN : 0 < N) {u : S} (h : aliveAt m u ≠ 0) :
    (groupLife ξ N m).power u =
      oneValue ξ (aliveAt m u) + 1 / ξ * Real.logb 2 (N / number (aliveAt m u)) := by
  have hA := aggLow_pos ξ h (aliveAt_pos hm u)
  have hk : 0 < number (aliveAt m u) := number_pos ⟨h, aliveAt_pos hm u⟩
  simp only [groupLife, oneValue, levelL]
  rw [Real.logb_div hA.ne' hN.ne', Real.logb_div hA.ne' hk.ne', Real.logb_div hN.ne' hk.ne']
  ring

/-- **No other life with this number will do**, except for its power while no member is alive.

* `hm`, `hN`, `h`: `Lives.PosNumbers m`; `0 < N`; `Entity.LivesFor p Births.countThere m N l`
* `S`: the situations (implicit)
* `p`: the parameters
* `m`: the group (implicit), `hm`: all numbers are positive
* `N`: the number of humans of the one player (implicit), `hN`: positive
* `l`: its life (implicit), `h`: it lives for the group
* `u`: a situation

The result: it is alive exactly if some member is, and then its power is that of `groupLife`. -/
theorem there_unique (p : LongPar) {m : Population (Life S)} (hm : PosNumbers m) {N : ℝ}
    (hN : 0 < N) {l : Life S} (h : LivesFor p countThere m N l) (u : S) :
    (l.alive u ↔ aliveAt m u ≠ 0) ∧ (l.alive u → l.power u = (groupLife p.ξ N m).power u) := by
  have e := ((livesFor_iff p _ hm hN l).1 h u u).trans
    ((livesFor_iff p _ hm hN _).1 (livesFor_there p hm hN) u u).symm
  have hi : l.alive u ↔ aliveAt m u ≠ 0 := by
    by_cases ha : l.alive u <;> by_cases hb : (groupLife p.ξ N m).alive u
    · exact iff_of_true ha hb
    · rw [(counted_one p N l u u).1 ha, (counted_one p N _ u u).2 hb] at e
      exact absurd e (mul_pos hN (lowOf_pos _ _)).ne'
    · rw [(counted_one p N l u u).2 ha, (counted_one p N _ u u).1 hb] at e
      exact absurd e.symm (mul_pos hN (lowOf_pos _ _)).ne'
    · exact iff_of_false ha hb
  refine ⟨hi, fun ha => ?_⟩
  rw [(counted_one p N l u u).1 ha, (counted_one p N _ u u).1 (hi.1 ha)] at e
  exact lowOf_inj p.ξ_pos.ne' (mul_left_cancel₀ hN.ne' e)

/-! ### The formula for one time -/

/-- **Rule (A): the formula for one time holds at all times**, whenever the members live.

* `h0`, `hm`: `m ≠ 0`; `Lives.PosNumbers m`
* `S`: the situations (implicit)
* `p`: the parameters
* `m`: the group (implicit), `hm`: somebody is there, all numbers are positive
* `alive`: when the one player is said to be alive; it does not matter

The result: the number of all members with the value over all members lives for the group. -/
theorem livesFor_all (p : LongPar) {m : Population (Life S)} (h0 : m ≠ 0) (hm : PosNumbers m)
    (alive : S → Prop) : LivesFor p countAll m (number m)
      ⟨fun u => oneValue p.ξ (m.map fun q => (q.1, q.2.power u)), alive⟩ := by
  have hp : ∀ u, Pool.Peopled (m.map fun q => (q.1, q.2.power u)) := fun u =>
    ⟨fun h => h0 (Multiset.map_eq_zero.1 h), fun q hq => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
      exact hm r hr⟩
  have hn : ∀ u, number (m.map fun q => (q.1, q.2.power u)) = number m := fun u => by
    simp [number, Multiset.map_map]
  refine (livesFor_iff p _ hm (number_pos ⟨h0, hm⟩) _).2 fun s u => ?_
  rw [counted_all p m s u, ← number_mul_lowOf p.ξ_pos.ne' (hp u), hn u]
  exact ((counted_cons p countAll _ _ 0 s u).1 trivial).trans (add_zero _)

open Classical in
/-- **All who are ever alive are counted**: the same formula, over the members who live in some
situation of the model, with their number.

* `hm`: `Lives.PosNumbers m`
* `S`: the situations (implicit)
* `p`: the parameters
* `m`: the group (implicit), `hm`: all numbers are positive
* `h0`: some member lives in some situation

The result: this number and this value live for the group. -/
theorem livesFor_ever (p : LongPar) {m : Population (Life S)} (hm : PosNumbers m)
    (h0 : (m.filter fun q => ∃ u, q.2.alive u) ≠ 0) :
    LivesFor p countEver m (number (m.filter fun q => ∃ u, q.2.alive u))
      ⟨fun u => oneValue p.ξ ((m.filter fun q => ∃ u, q.2.alive u).map fun q =>
        (q.1, q.2.power u)), fun _ => True⟩ := by
  have hm' : PosNumbers (m.filter fun q => ∃ u, q.2.alive u) := fun q hq =>
    hm q (Multiset.mem_of_mem_filter hq)
  have hN := number_pos ⟨h0, hm'⟩
  have e : ∀ s u, counted p countEver m s u =
      counted p countAll (m.filter fun q => ∃ u, q.2.alive u) s u := fun s u => by
    clear hN hm' h0 hm
    induction m using Multiset.induction_on with
    | empty => rfl
    | cons q m ih =>
      by_cases h : ∃ u, q.2.alive u
      · rw [Multiset.filter_cons_of_pos (p := fun q : ℝ × Life S => ∃ u, q.2.alive u) m h]
        exact ((counted_cons p countEver q.1 q.2 m s u).1 h).trans ((congrArg (_ + ·) ih).trans
          ((counted_cons p countAll q.1 q.2 _ s u).1 trivial).symm)
      · rw [Multiset.filter_cons_of_neg (p := fun q : ℝ × Life S => ∃ u, q.2.alive u) m h]
        exact ((counted_cons p countEver q.1 q.2 m s u).2 h).trans ih
  refine (livesFor_iff p _ hm hN _).2 fun s u => ?_
  rw [e s u, ← (livesFor_iff p _ hm' hN _).1 (livesFor_all p h0 hm' fun _ => True) s u]
  exact ((counted_cons p countEver _ _ 0 s u).1 ⟨u, trivial⟩).trans
    ((counted_cons p countAll _ _ 0 s u).1 trivial).symm

/-- **Rule (B): when the value of those alive is right** with a given number of humans: exactly if
that many humans of the group are alive whenever one is.

* `hm`, `hN`: `Lives.PosNumbers m`; `0 < N`
* `S`: the situations (implicit)
* `p`: the parameters
* `m`: the group (implicit), `hm`: all numbers are positive
* `N`: the number of humans of the one player (implicit), `hN`: positive

The result is the equivalence. -/
theorem value_alive_iff (p : LongPar) {m : Population (Life S)} (hm : PosNumbers m) {N : ℝ}
    (hN : 0 < N) : LivesFor p countThere m N
        ⟨fun u => oneValue p.ξ (aliveAt m u), fun u => aliveAt m u ≠ 0⟩ ↔
      ∀ u, aliveAt m u ≠ 0 → number (aliveAt m u) = N := by
  rw [livesFor_iff p _ hm hN]
  have key : ∀ s u, aliveAt m u ≠ 0 → (counted p countThere {(N, ⟨fun u => oneValue p.ξ
      (aliveAt m u), fun u => aliveAt m u ≠ 0⟩)} s u = counted p countThere m s u ↔
        number (aliveAt m u) = N) := fun s u h => by
    rw [(counted_one p N _ s u).1 h, counted_there p m s u,
      ← number_mul_lowOf p.ξ_pos.ne' ⟨h, aliveAt_pos hm u⟩]
    exact ⟨fun e => (mul_right_cancel₀ (lowOf_pos _ _).ne' e).symm, fun e => by rw [e]⟩
  refine ⟨fun H u h => (key u u h).1 (H u u), fun H s u => ?_⟩
  by_cases h : aliveAt m u = 0
  · rw [(counted_one p N _ s u).2 (not_not.2 h), counted_there p m s u, h]
    rfl
  · exact (key s u h).2 (H u h)

/-- **Rule (B): when the formula for one time is right**, the number of all members with the value
over all members: exactly if in every situation all members live or none does.

* `h0`, `hm`: `m ≠ 0`; `Lives.PosNumbers m`
* `S`: the situations (implicit)
* `p`: the parameters
* `m`: the group (implicit), `h0`: somebody is there, `hm`: all numbers are positive

The result is the equivalence. -/
theorem value_all_iff (p : LongPar) {m : Population (Life S)} (h0 : m ≠ 0) (hm : PosNumbers m) :
    LivesFor p countThere m (number m) ⟨fun u => oneValue p.ξ (m.map fun q => (q.1, q.2.power u)),
        fun u => aliveAt m u ≠ 0⟩ ↔
      ∀ u, (∃ q ∈ m, q.2.alive u) → ∀ q ∈ m, q.2.alive u := by
  classical
  have hN : 0 < number m := number_pos ⟨h0, hm⟩
  have hex : ∀ u, aliveAt m u ≠ 0 ↔ ∃ q ∈ m, q.2.alive u := fun u => by
    simp [aliveAt, Multiset.filter_eq_nil]
  have all := (livesFor_iff p _ hm hN _).1 (livesFor_all p h0 hm fun u => aliveAt m u ≠ 0)
  have one : ∀ (l : Life S) s u, l.alive u → counted p countThere {(number m, l)} s u =
      counted p countAll {(number m, l)} s u := fun l s u hl =>
    ((counted_one p _ l s u).1 hl).trans
      (((counted_cons p countAll _ _ 0 s u).1 trivial).trans (add_zero _)).symm
  -- what the dead and the unborn would add
  have split : ∀ s u, counted p countAll m s u = counted p countThere m s u +
      counted p countAll (m.filter fun q => ¬ q.2.alive u) s u := fun s u => by
    rw [counted_there, counted_all, counted_all]
    unfold aggLow aliveAt
    rw [← Multiset.sum_add, ← Multiset.map_add, ← Multiset.map_add, Multiset.filter_add_not]
  have rest : ∀ s u, counted p countAll (m.filter fun q => ¬ q.2.alive u) s u = 0 ↔
      ∀ q ∈ m, q.2.alive u := fun s u => by
    constructor
    · intro h q hq
      by_contra hd
      have hr : (m.filter fun q => ¬ q.2.alive u) ≠ 0 := fun e => Multiset.notMem_zero q
        (e ▸ Multiset.mem_filter.2 ⟨hq, hd⟩)
      rw [counted_all] at h
      refine absurd h (aggLow_pos p.ξ (fun e => hr (Multiset.map_eq_zero.1 e)) fun r hr => ?_).ne'
      obtain ⟨r', h', rfl⟩ := Multiset.mem_map.1 hr
      exact hm r' (Multiset.mem_of_mem_filter h')
    · intro h
      rw [Multiset.filter_eq_nil.2 fun q hq => not_not.2 (h q hq)]
      rfl
  rw [livesFor_iff p _ hm hN]
  refine ⟨fun H u hu => (rest u u).1 ?_, fun H s u => ?_⟩
  · have e := (one _ u u ((hex u).2 hu)).symm.trans (H u u)
    rw [all u u, split u u] at e
    linarith
  · by_cases h : ∃ q ∈ m, q.2.alive u
    · rw [one _ s u ((hex u).2 h), all s u, split s u, (rest s u).2 (H u h), add_zero]
    · have h' : aliveAt m u = 0 := not_not.1 fun h' => h ((hex u).1 h')
      rw [(counted_one p _ _ s u).2 (not_not.2 h'), counted_there p m s u, h']
      rfl

/-! ### Those alive at the evaluation -/

/-- **Rule (C): no single life lives for the group** if the same situation, seen from two
evaluations, has two different sums, and in both somebody of the group is counted.

* `u`: a situation (implicit)
* `hm`: `Lives.PosNumbers m`
* `hne`: `Births.counted p Births.countNow m s u ≠ Births.counted p Births.countNow m s' u`
* `S`: the situations (implicit)
* `p`: the parameters
* `m`: the group (implicit), `hm`: all numbers are positive
* `s`, `s'`: the two evaluations (implicit), `u`: the situation (implicit)
* `h`, `h'`: in both somebody is counted, `hne`: the sums differ

The result: there are no number and no life. -/
theorem now_none (p : LongPar) {m : Population (Life S)} (hm : PosNumbers m) {s s' u : S}
    (h : counted p countNow m s u ≠ 0) (h' : counted p countNow m s' u ≠ 0)
    (hne : counted p countNow m s u ≠ counted p countNow m s' u) :
    ¬ ∃ N l, 0 < N ∧ LivesFor p countNow m N l := by
  rintro ⟨N, l, hN, H⟩
  have H := (livesFor_iff p _ hm hN l).1 H
  have one : ∀ s, counted p countNow m s u ≠ 0 →
      counted p countNow m s u = N * lowOf p.ξ (l.power u) := fun s hs => by
    rw [← H s u] at hs ⊢
    by_cases ha : l.alive s
    · exact ((counted_cons p countNow N l 0 s u).1 ha).trans (add_zero _)
    · exact absurd ((counted_cons p countNow N l 0 s u).2 ha) hs
  exact hne ((one s h).trans (one s' h').symm)

/-! ### The smallest case -/

/-- a group of two humans, one of whom is born: the power of both is always 0. The situations are
`false`, before the birth, and `true`, after it. It has no parameters. The result is a
population of lives. -/
def newborn : Population (Life Bool) :=
  (1, ⟨fun _ => 0, fun _ => True⟩) ::ₘ {(1, ⟨fun _ => 0, fun u => u = true⟩)}

/-- **A birth in the group.**

* `p`: the parameters

The result, for the two members of `newborn`: under rule (A) two humans with the power 0 live for
them; under rule (B) no number of humans does with the value of those alive, which is always 0;
under rule (C) no number of humans and no life do. -/
theorem birth_example (p : LongPar) :
    LivesFor p countAll newborn 2 ⟨fun _ => 0, fun _ => True⟩ ∧
      (¬ ∃ N, 0 < N ∧ LivesFor p countThere newborn N ⟨fun _ => 0, fun _ => True⟩) ∧
      ¬ ∃ N l, 0 < N ∧ LivesFor p countNow newborn N l := by
  have hm : PosNumbers newborn := fun q hq => by
    rcases Multiset.mem_cons.1 hq with rfl | h
    · exact one_pos
    · obtain rfl := Multiset.mem_singleton.1 h
      exact one_pos
  have h1 : ∀ w (s u : Bool), (w Bool ⟨fun _ => 0, fun _ => True⟩ s u) →
      (w Bool ⟨fun _ => 0, fun u => u = true⟩ s u) → counted p w newborn s u = 2 :=
    fun w s u a b => by
      rw [newborn, (counted_cons p w _ _ _ s u).1 a, ← Multiset.cons_zero,
        (counted_cons p w _ _ _ s u).1 b]
      simp [counted, lowOf]
      norm_num
  have h2 : ∀ w (s u : Bool), (w Bool ⟨fun _ => 0, fun _ => True⟩ s u) →
      (¬ w Bool ⟨fun _ => 0, fun u => u = true⟩ s u) → counted p w newborn s u = 1 :=
    fun w s u a b => by
      rw [newborn, (counted_cons p w _ _ _ s u).1 a, ← Multiset.cons_zero,
        (counted_cons p w _ _ _ s u).2 b]
      simp [counted, lowOf]
  refine ⟨(livesFor_iff p _ hm two_pos _).2 fun s u => ?_, ?_, ?_⟩
  · rw [h1 countAll s u trivial trivial]
    simp [counted, lowOf, countAll]
  · rintro ⟨N, hN, H⟩
    have H := (livesFor_iff p _ hm hN _).1 H
    have e0 := H false false
    have e1 := H true true
    rw [(counted_one p N _ _ _).1 trivial] at e0 e1
    rw [h2 countThere false false trivial Bool.false_ne_true] at e0
    rw [h1 countThere true true trivial rfl] at e1
    exact absurd (e0.symm.trans e1) (by norm_num)
  · have e0 : counted p countNow newborn false true = 1 :=
      h2 countNow false true trivial Bool.false_ne_true
    have e1 : counted p countNow newborn true true = 2 := h1 countNow true true trivial rfl
    exact now_none p hm (e0 ▸ one_ne_zero) (e1 ▸ two_ne_zero) (by rw [e0, e1]; norm_num)

end Entity

end SafeAgents
