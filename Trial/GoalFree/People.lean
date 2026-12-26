import Trial.GoalFree.Family
import Trial.GoalFree.Outlook
import Trial.Power.WholeAggForm

/-!
# Trial: several persons, each with a situation of their own

Definitions for review (plan rule 37), and the theorem that gives the form. So far
(`Situations.lean`) one human has a situation: plans, outcomes with volumes, and delays. Here
several players have one each. What is valued is the finite multiset of the pairs `(w, S)`: a player
who stands for `w > 0` humans has the situation `S`. No goal is named, and no separate metric for
one human: the value `alone Φ S` of the situation `S` for one human alone is a part of the value `Φ`
of all.

The axioms on several persons:

* `AxiomPeopleSplit`: a player who stands for `w + w′` humans counts as two players with the same
  situation who stand for `w` and for `w′` humans.
* `AxiomPeopleSeparable`: if the same further player joins two groups, the comparison of the groups
  does not change. The groups may differ in size.
* `AxiomPeopleAlike`: if afterwards everybody has the same further, unrelated situation, the value
  rises by the value of that situation for one human alone. For a group of one human this is the
  axiom `AxiomOneAfterOther` (`oneAfterOther_of_alike`).
* `AxiomPeopleNoComp`: there are a group and a further player whose situation, however good it is,
  does not make up for the rest.

**The theorem** `people_form`: the first three give
`Φ(m) = −(1/ξ) log₂ ∑ w 2^(−ξ X(S))` with `X = alone Φ` and one number `ξ ≠ 0`. That a person enters
only through the value of the situation for this person alone need not be asked. The proof
reads off the laws of joining (`WholeAgg.JoinLaws`) for each situation, so it rests on
`Trial/Power/WholeAggJoin.lean`. It uses that every number from 0 on is the value of some situation
for one human alone, which the axioms on one human give (`PeopleForm.lean`).

**Status**: definitions, for review; theorems proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

namespace GoalFree

open WholeAgg WholeLow

variable {σ : Type*} [Outlook σ]

/-! ### Groups of people and the axioms -/

/-- **A group of people**: at least one player, each with a positive number of humans and a sound
situation.

* `σ`, `[Outlook σ]`: the type of the situations that people can be in (implicit): for each of them
  it is known whether it is sound, and what it is to have one situation after another
* `m`: the multiset of the pairs (number of humans, situation)

The result is a proposition, the conjunction of the fields. -/
structure IsPeople (m : Multiset (ℝ × σ)) : Prop where
  /-- there is a player -/
  ne_zero : m ≠ 0
  /-- every player stands for a positive number of humans and has a sound situation -/
  member : ∀ q ∈ m, 0 < q.1 ∧ Outlook.Ok q.2

/-- **The value for one human alone.**

* `σ`: the type of the situations (implicit)
* `Φ`: the value of a group
* `S`: the situation of the human

The result is the value of the group that consists of this one human. -/
def alone (Φ : Multiset (ℝ × σ) → ℝ) (S : σ) : ℝ := Φ {(1, S)}

/-- **Everybody has the same further situation afterwards**, unrelated to the first.

* `σ`, `[Outlook σ]`: the type of the situations that people can be in (implicit): for each of them
  it is known whether it is sound, and what it is to have one situation after another
* `T`: the further situation
* `m`: the group

The result is the group in which `S.andThen T` stands in the place of each situation `S`. -/
noncomputable def alike (T : σ) (m : Multiset (ℝ × σ)) :
    Multiset (ℝ × σ) := m.map fun q => (q.1, Outlook.andThen q.2 T)

/-- **Split**: a player who stands for `w + w′` humans counts as two players with the same situation
who stand for `w` and for `w′` humans.

* `σ`, `[Outlook σ]`: the type of the situations that people can be in (implicit): for each of them
  it is known whether it is sound, and what it is to have one situation after another
* `Φ`: the value of a group

The axiom quantifies over the numbers `w`, `w'`, the situation `S` and the rest `m` of the group.
The result is a proposition. -/
def AxiomPeopleSplit (Φ : Multiset (ℝ × σ) → ℝ) : Prop :=
  ∀ (w w' : ℝ) (S : σ) (m : Multiset (ℝ × σ)),
    IsPeople ((w, S) ::ₘ (w', S) ::ₘ m) → Φ ((w + w', S) ::ₘ m) = Φ ((w, S) ::ₘ (w', S) ::ₘ m)

/-- **Separable**: one and the same further player does not change the comparison of two groups,
whatever their sizes.

* `σ`, `[Outlook σ]`: the type of the situations that people can be in (implicit): for each of them
  it is known whether it is sound, and what it is to have one situation after another
* `Φ`: the value of a group

The axiom quantifies over the further player, with the number `w` and the situation `S`, and the
groups `m`, `m'`. The result is a proposition. -/
def AxiomPeopleSeparable (Φ : Multiset (ℝ × σ) → ℝ) : Prop :=
  ∀ (w : ℝ) (S : σ) (m m' : Multiset (ℝ × σ)), 0 < w → Outlook.Ok S → IsPeople m →
    IsPeople m' → (Φ ((w, S) ::ₘ m) ≤ Φ ((w, S) ::ₘ m') ↔ Φ m ≤ Φ m')

/-- **The same for everybody**: if afterwards everybody has the same further, unrelated situation,
the value rises by the value of that situation for one human alone.

* `σ`, `[Outlook σ]`: the type of the situations that people can be in (implicit): for each of them
  it is known whether it is sound, and what it is to have one situation after another
* `Φ`: the value of a group

The axiom quantifies over the further situation `T` and the group `m`. The result is a
proposition. -/
def AxiomPeopleAlike (Φ : Multiset (ℝ × σ) → ℝ) : Prop :=
  ∀ (T : σ) (m : Multiset (ℝ × σ)), Outlook.Ok T → IsPeople m →
    Φ (alike T m) = Φ m + alone Φ T

/-- **No compensation**: for some group and some further player, no situation of that player makes
up for the rest.

* `σ`, `[Outlook σ]`: the type of the situations that people can be in (implicit): for each of them
  it is known whether it is sound, and what it is to have one situation after another
* `Φ`: the value of a group

The axiom asks for the number `w` of humans for whom the further player stands, the bound `B` and
the group `m`. The result is a proposition. -/
def AxiomPeopleNoComp (Φ : Multiset (ℝ × σ) → ℝ) : Prop :=
  ∃ (w B : ℝ) (m : Multiset (ℝ × σ)), 0 < w ∧ IsPeople m ∧
    ∀ S : σ, Outlook.Ok S → Φ ((w, S) ::ₘ m) ≤ B

/-- **The axioms on several persons**, without "no compensation".

* `σ`, `[Outlook σ]`: the type of the situations that people can be in (implicit): for each of them
  it is known whether it is sound, and what it is to have one situation after another
* `Φ`: the value of a group

The result is a proposition, the conjunction of the fields. -/
structure PeopleAxioms (Φ : Multiset (ℝ × σ) → ℝ) : Prop where
  /-- a player for several humans can be split -/
  split : AxiomPeopleSplit Φ
  /-- a further player does not change a comparison of groups -/
  separable : AxiomPeopleSeparable Φ
  /-- the same further situation for everybody adds its value for one human -/
  alike : AxiomPeopleAlike Φ

/-- **The power of all, from a metric for one human**: `−(1/ξ) log₂ ∑ w 2^(−ξ X(S))`.

* `σ`: the situations that a person can be in (implicit)
* `ξ`: the exponent; for `ξ > 0` it says how much a lack of power weighs, for `ξ < 0` an abundance
* `X`: the metric for one human
* `m`: the group

The result is a real, in bits. -/
noncomputable def peoplePower (ξ : ℝ) (X : σ → ℝ) (m : Multiset (ℝ × σ)) : ℝ :=
  aggOf ξ (m.map fun q => (q.1, X q.2))

/-! ### Joining two groups -/

/-- one player is a group.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hw`, `hS`: `0 < w`; `GoalFree.Outlook.Ok S`
* `w`: the number of humans (implicit), with `hw`: positive
* `S`: the situation (implicit), with `hS`: sound

The result is `IsPeople {(w, S)}`. -/
theorem isPeople_one {w : ℝ} {S : σ} (hw : 0 < w) (hS : Outlook.Ok S) : IsPeople {(w, S)} :=
  ⟨Multiset.singleton_ne_zero _, fun q hq => by
    rw [Multiset.mem_singleton.1 hq]
    exact ⟨hw, hS⟩⟩

/-- two groups together are a group.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hm`, `hm'`: `GoalFree.IsPeople m`; `GoalFree.IsPeople m'`
* `m`, `m'`: the groups (implicit), with `hm`, `hm'`

The result is `IsPeople (m + m')`. -/
theorem IsPeople.add {m m' : Multiset (ℝ × σ)} (hm : IsPeople m) (hm' : IsPeople m') :
    IsPeople (m + m') :=
  ⟨fun h => hm.ne_zero (Multiset.eq_zero_of_forall_notMem fun q hq =>
      Multiset.notMem_zero q (h ▸ Multiset.mem_add.2 (Or.inl hq))),
    fun q hq => (Multiset.mem_add.1 hq).elim (hm.member q) (hm'.member q)⟩

/-- a group stays one if everybody has a further situation afterwards.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hT`, `hm`: `GoalFree.Outlook.Ok T`; `GoalFree.IsPeople m`
* `T`: the further situation (implicit), with `hT`: sound
* `m`: the group (implicit), with `hm`

The result is `IsPeople (alike T m)`. -/
theorem IsPeople.alike {T : σ} (hT : Outlook.Ok T) {m : Multiset (ℝ × σ)}
    (hm : IsPeople m) : IsPeople (alike T m) :=
  ⟨fun h => hm.ne_zero (Multiset.map_eq_zero.1 h), fun q hq => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    exact ⟨(hm.member p hp).1, Outlook.ok_andThen (hm.member p hp).2 hT⟩⟩

/-- **for one human alone**, "the same for everybody" is the axiom on two unrelated situations.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `ha`: `GoalFree.AxiomPeopleAlike Φ`
* `Φ`: the value of a group (implicit), with `ha`: the axiom

The result is `AxiomOneAfterOther (alone Φ)`. -/
theorem oneAfterOther_of_alike {Φ : Multiset (ℝ × σ) → ℝ} (ha : AxiomPeopleAlike Φ) :
    Outlook.AxiomOneAfterOther (alone Φ) := fun S T hS hT => by
  have e := ha T {(1, S)} hT (isPeople_one one_pos hS)
  rw [alike, Multiset.map_singleton] at e
  exact e

section Join

variable {Φ : Multiset (ℝ × σ) → ℝ}

/-- the same further players do not change a comparison.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hs`, `hz`, `hm`, `hm'`: `GoalFree.AxiomPeopleSeparable Φ`; `∀ q ∈ z, 0 < q.1 ∧
  GoalFree.Outlook.Ok q.2`; `GoalFree.IsPeople m`; `GoalFree.IsPeople m'`
* `Φ`: the value of a group (implicit), with `hs`: separable
* `z`: the further players, possibly none (implicit), with `hz`: each is sound
* `m`, `m'`: the groups (implicit), with `hm`, `hm'`

The result is the equivalence of the two comparisons. -/
theorem people_add_le (hs : AxiomPeopleSeparable Φ) {z m m' : Multiset (ℝ × σ)}
    (hz : ∀ q ∈ z, 0 < q.1 ∧ Outlook.Ok q.2) (hm : IsPeople m) (hm' : IsPeople m') :
    Φ (z + m) ≤ Φ (z + m') ↔ Φ m ≤ Φ m' := by
  induction z using Multiset.induction_on with
  | empty => rw [zero_add, zero_add]
  | cons q z ih =>
    have hz' : ∀ r ∈ z, 0 < r.1 ∧ Outlook.Ok r.2 := fun r hr => hz r (Multiset.mem_cons_of_mem hr)
    have g : ∀ {n : Multiset (ℝ × σ)}, IsPeople n → IsPeople (z + n) := fun {n} hn =>
      ⟨fun h => hn.ne_zero (Multiset.eq_zero_of_forall_notMem fun q hq =>
        Multiset.notMem_zero q (h ▸ Multiset.mem_add.2 (Or.inr hq))),
        fun r hr => (Multiset.mem_add.1 hr).elim (hz' r) (hn.member r)⟩
    have hq := hz q (Multiset.mem_cons_self _ _)
    rw [Multiset.cons_add, Multiset.cons_add]
    exact (hs q.1 q.2 _ _ hq.1 hq.2 (g hm) (g hm')).trans (ih hz')

/-- groups of the same value may replace each other.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hs`, `ha`, `ha'`, `hb`: `GoalFree.AxiomPeopleSeparable Φ`; `GoalFree.IsPeople a`;
  `GoalFree.IsPeople a'`; `GoalFree.IsPeople b`
* `hb'`: `GoalFree.IsPeople b'`
* `Φ`: the value of a group (implicit), with `hs`: separable
* `a`, `a'`, `b`, `b'`: the groups (implicit), with `ha`, `ha'`, `hb`, `hb'`
* `h`, `h'`: the values agree

The result is `Φ (a + b) = Φ (a' + b')`. -/
theorem people_congr (hs : AxiomPeopleSeparable Φ) {a a' b b' : Multiset (ℝ × σ)}
    (ha : IsPeople a) (ha' : IsPeople a') (hb : IsPeople b) (hb' : IsPeople b') (h : Φ a = Φ a')
    (h' : Φ b = Φ b') : Φ (a + b) = Φ (a' + b') := by
  have key : ∀ {c n n' : Multiset (ℝ × σ)}, IsPeople c → IsPeople n → IsPeople n' →
      Φ n = Φ n' → Φ (c + n) = Φ (c + n') := fun hc hn hn' e =>
    le_antisymm ((people_add_le hs hc.member hn hn').2 e.le)
      ((people_add_le hs hc.member hn' hn).2 e.ge)
  rw [key ha hb hb' h', add_comm a, add_comm a']
  exact key hb' ha ha' h

/-- **The value of two groups together, as a function of their two values**: each group is replaced
by one human whose situation has the value of the group, after both have been raised above 0.

* `σ`: the situations that a person can be in (implicit)
* `Φ`: the value of a group
* `pt`: for each number from 0 on a situation that has this value for one human alone
* `x`, `y`: the two values

The result is a real. -/
noncomputable def joinOf (Φ : Multiset (ℝ × σ) → ℝ) (pt : ℝ → σ) (x y : ℝ) : ℝ :=
  Φ ({(1, pt (x + (|x| + |y|)))} + {(1, pt (y + (|x| + |y|)))}) - (|x| + |y|)

variable {pt : ℝ → σ}

/-- the amount by which the values are raised does not matter.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hs`, `ha`, `hx`, `hy`: `GoalFree.AxiomPeopleSeparable Φ`; `GoalFree.AxiomPeopleAlike Φ`; `0 ≤ x +
  t`; `0 ≤ y + t`
* `hpt`: `∀ (x : ℝ), 0 ≤ x → GoalFree.Outlook.Ok (pt x) ∧ GoalFree.alone Φ (pt x) = x`
* `Φ`: the value of a group (implicit), with `hs`: separable, `ha`: the same for everybody
* `pt`: the situations (implicit), with `hpt`: they are sound and have the values
* `x`, `y`: the two values (implicit)
* `t`: the amount (implicit), with `hx`, `hy`: no value is negative after raising by it

The result is `joinOf Φ pt x y`, read at the amount `t`. -/
theorem joinOf_eq (hs : AxiomPeopleSeparable Φ) (ha : AxiomPeopleAlike Φ)
    (hpt : ∀ x, 0 ≤ x → Outlook.Ok (pt x) ∧ alone Φ (pt x) = x) {x y t : ℝ} (hx : 0 ≤ x + t)
    (hy : 0 ≤ y + t) : joinOf Φ pt x y = Φ ({(1, pt (x + t))} + {(1, pt (y + t))}) - t := by
  have one : ∀ {z : ℝ}, 0 ≤ z → IsPeople {(1, pt z)} := fun hz => isPeople_one one_pos (hpt _ hz).1
  have key : ∀ s t : ℝ, s ≤ t → 0 ≤ x + s → 0 ≤ y + s →
      Φ ({(1, pt (x + t))} + {(1, pt (y + t))}) =
        Φ ({(1, pt (x + s))} + {(1, pt (y + s))}) + (t - s) := fun s t hst h1 h2 => by
    obtain ⟨oT, vT⟩ := hpt (t - s) (sub_nonneg.2 hst)
    have h1' : 0 ≤ x + t := by linarith
    have h2' : 0 ≤ y + t := by linarith
    have e : ∀ {z : ℝ}, 0 ≤ z + s → 0 ≤ z + t →
        Φ {(1, pt (z + t))} = Φ (alike (pt (t - s)) {(1, pt (z + s))}) := fun {z} hz hz' => by
      rw [ha _ _ oT (one hz), vT]
      have a1 : Φ {(1, pt (z + t))} = z + t := (hpt _ hz').2
      have a2 : Φ {(1, pt (z + s))} = z + s := (hpt _ hz).2
      rw [a1, a2]
      ring
    rw [people_congr hs (one h1') ((one h1).alike oT) (one h2') ((one h2).alike oT) (e h1 h1')
      (e h2 h2'), alike, alike, ← Multiset.map_add]
    have b := ha _ _ oT ((one h1).add (one h2))
    rw [alike, vT] at b
    exact b
  have h0 : 0 ≤ x + (|x| + |y|) := by linarith [neg_abs_le x, abs_nonneg y]
  have h0' : 0 ≤ y + (|x| + |y|) := by linarith [neg_abs_le y, abs_nonneg x]
  rw [joinOf]
  rcases le_total (|x| + |y|) t with h | h
  · rw [key _ _ h h0 h0']
    ring
  · rw [key _ _ h hx hy]
    ring

/-- **two groups enter the value of both together through their own values.**

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hs`, `ha`, `hm`, `hm'`: `GoalFree.AxiomPeopleSeparable Φ`; `GoalFree.AxiomPeopleAlike Φ`;
  `GoalFree.IsPeople m`; `GoalFree.IsPeople m'`
* `hpt`: `∀ (x : ℝ), 0 ≤ x → GoalFree.Outlook.Ok (pt x) ∧ GoalFree.alone Φ (pt x) = x`
* `Φ`: the value of a group (implicit), with `hs`: separable, `ha`: the same for everybody
* `pt`: the situations (implicit), with `hpt`: they are sound and have the values
* `m`, `m'`: the groups (implicit), with `hm`, `hm'`

The result is `Φ (m + m') = joinOf Φ pt (Φ m) (Φ m')`. -/
theorem people_add (hs : AxiomPeopleSeparable Φ) (ha : AxiomPeopleAlike Φ)
    (hpt : ∀ x, 0 ≤ x → Outlook.Ok (pt x) ∧ alone Φ (pt x) = x) {m m' : Multiset (ℝ × σ)}
    (hm : IsPeople m) (hm' : IsPeople m') : Φ (m + m') = joinOf Φ pt (Φ m) (Φ m') := by
  obtain ⟨t, ht⟩ : ∃ t, t = |Φ m| + |Φ m'| := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 : 0 ≤ Φ m + t := by linarith [neg_abs_le (Φ m), abs_nonneg (Φ m')]
  have h2 : 0 ≤ Φ m' + t := by linarith [neg_abs_le (Φ m'), abs_nonneg (Φ m)]
  obtain ⟨oT, vT⟩ := hpt t t0
  have e : ∀ {n : Multiset (ℝ × σ)}, IsPeople n → 0 ≤ Φ n + t →
      Φ (alike (pt t) n) = Φ {(1, pt (Φ n + t))} := fun {n} hn h0 => by
    rw [ha _ _ oT hn, vT]
    exact (hpt _ h0).2.symm
  have b := ha _ _ oT (hm.add hm')
  rw [vT, alike, Multiset.map_add] at b
  have c := people_congr hs (hm.alike oT) (isPeople_one one_pos (hpt _ h1).1) (hm'.alike oT)
    (isPeople_one one_pos (hpt _ h2).1) (e hm h1) (e hm' h2)
  rw [joinOf_eq hs ha hpt h1 h2, ← c]
  exact eq_sub_of_add_eq b.symm

/-- **The laws of joining hold for each situation**: the bridge to
`Trial/Power/WholeAggJoin.lean`.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `h`, `hS`: `GoalFree.PeopleAxioms Φ`; `GoalFree.Outlook.Ok S`
* `hpt`: `∀ (x : ℝ), 0 ≤ x → GoalFree.Outlook.Ok (pt x) ∧ GoalFree.alone Φ (pt x) = x`
* `Φ`: the value of a group (implicit), with `h`: the axioms on several persons
* `pt`: the situations (implicit), with `hpt`: they are sound and have the values
* `S`: a situation (implicit), with `hS`: sound

The result is `JoinLaws` of `joinOf Φ pt` and of the value of a player with the situation `S`, as a
function of the number of humans, less its value for one human. -/
theorem people_joinLaws (h : PeopleAxioms Φ)
    (hpt : ∀ x, 0 ≤ x → Outlook.Ok (pt x) ∧ alone Φ (pt x) = x) {S : σ} (hS : Outlook.Ok S) :
    JoinLaws (joinOf Φ pt) fun w => Φ {(w, S)} - alone Φ S := by
  have J := fun {x y t : ℝ} => joinOf_eq h.separable h.alike hpt (x := x) (y := y) (t := t)
  have A := fun {m m' : Multiset (ℝ × σ)} =>
    people_add h.separable h.alike hpt (m := m) (m' := m')
  have one : ∀ {z : ℝ}, 0 ≤ z → IsPeople {(1, pt z)} := fun hz => isPeople_one one_pos (hpt _ hz).1
  have val : ∀ {z : ℝ}, 0 ≤ z → Φ {(1, pt z)} = z := fun hz => (hpt _ hz).2
  have shift : ∀ x y s, joinOf Φ pt (x + s) (y + s) = joinOf Φ pt x y + s := fun x y s => by
    have a1 := neg_abs_le x
    have a2 := neg_abs_le y
    have a3 := neg_abs_le s
    have b1 := abs_nonneg x
    have b2 := abs_nonneg y
    rw [J (t := |x| + |y| + |s|) (by linarith) (by linarith),
      J (x := x) (y := y) (t := s + (|x| + |y| + |s|)) (by linarith) (by linarith), add_assoc x,
      add_assoc y]
    ring
  refine ⟨fun x y => ?_, fun x y z => ?_, fun x x' y => ?_, shift, sub_self _,
    fun w w' hw hw' => ?_⟩
  · have h1 : 0 ≤ x + (|x| + |y|) := by linarith [neg_abs_le x, abs_nonneg y]
    have h2 : 0 ≤ y + (|x| + |y|) := by linarith [neg_abs_le y, abs_nonneg x]
    rw [J h1 h2, J h2 h1, add_comm {(1, pt (x + (|x| + |y|)))}]
  · obtain ⟨t, ht⟩ : ∃ t, t = |x| + |y| + |z| := ⟨_, rfl⟩
    have b1 := abs_nonneg x
    have b2 := abs_nonneg y
    have b3 := abs_nonneg z
    have h1 : 0 ≤ x + t := by linarith [neg_abs_le x]
    have h2 : 0 ≤ y + t := by linarith [neg_abs_le y]
    have h3 : 0 ≤ z + t := by linarith [neg_abs_le z]
    have e1 : joinOf Φ pt (joinOf Φ pt x y) z + t =
        Φ ({(1, pt (x + t))} + {(1, pt (y + t))} + {(1, pt (z + t))}) := by
      rw [A ((one h1).add (one h2)) (one h3), A (one h1) (one h2), val h1, val h2, val h3, shift,
        shift]
    have e2 : joinOf Φ pt x (joinOf Φ pt y z) + t =
        Φ ({(1, pt (x + t))} + ({(1, pt (y + t))} + {(1, pt (z + t))})) := by
      rw [A (one h1) ((one h2).add (one h3)), A (one h2) (one h3), val h1, val h2, val h3, shift,
        shift]
    rw [← add_left_inj t, e1, e2, add_assoc]
  · obtain ⟨t, ht⟩ : ∃ t, t = |x| + |x'| + |y| := ⟨_, rfl⟩
    have b1 := abs_nonneg x
    have b2 := abs_nonneg x'
    have b3 := abs_nonneg y
    have h1 : 0 ≤ x + t := by linarith [neg_abs_le x]
    have h2 : 0 ≤ x' + t := by linarith [neg_abs_le x']
    have h3 : 0 ≤ y + t := by linarith [neg_abs_le y]
    rw [J h1 h3, J h2 h3, sub_le_sub_iff_right, add_comm, add_comm {(1, pt (x' + t))},
      people_add_le h.separable (one h3).member (one h1) (one h2), val h1, val h2,
      add_le_add_iff_right]
  · have e := h.split w w' S 0 ⟨Multiset.cons_ne_zero, fun q hq => by
      rcases Multiset.mem_cons.1 hq with rfl | hq
      · exact ⟨hw, hS⟩
      · rw [Multiset.mem_singleton.1 hq]
        exact ⟨hw', hS⟩⟩
    show Φ {(w + w', S)} - alone Φ S = _
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, shift,
      ← A (isPeople_one hw hS) (isPeople_one hw' hS)]
    exact congrArg (· + -alone Φ S) e

end Join

/-! ### The form -/

/-- **From the axioms on several persons to the form.** The value of a group is
`−(1/ξ) log₂ ∑ w 2^(−ξ X(S))`, where `X(S)` is the value of the situation `S` for one human alone.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `h`: `GoalFree.PeopleAxioms Φ`
* `Φ`: the value of a group (implicit), with `h`: the axioms on several persons
* `hr`: every number from 0 on is the value of some sound situation for one human alone

The result is one number `ξ ≠ 0` for all groups. -/
theorem people_form {Φ : Multiset (ℝ × σ) → ℝ} (h : PeopleAxioms Φ)
    (hr : ∀ x, 0 ≤ x → ∃ T : σ, Outlook.Ok T ∧ alone Φ T = x) :
    ∃ ξ : ℝ, ξ ≠ 0 ∧ ∀ m, IsPeople m → Φ m = peoplePower ξ (alone Φ) m := by
  classical
  obtain ⟨S₁, o1, _⟩ := hr 0 le_rfl
  obtain ⟨pt, hpt⟩ : ∃ pt : ℝ → σ, ∀ x, 0 ≤ x → Outlook.Ok (pt x) ∧ alone Φ (pt x) = x :=
    ⟨fun x => if hx : 0 ≤ x then (hr x hx).choose else S₁, fun x hx => by
      have e : (if hx : 0 ≤ x then (hr x hx).choose else S₁) = (hr x hx).choose :=
        dite_eq_left hx
      simp only [e]
      exact (hr x hx).choose_spec⟩
  have JL := fun {S : σ} (hS : Outlook.Ok S) => people_joinLaws h hpt hS
  -- the value of two humans in the same situation, less that of one, is the same for all situations
  obtain ⟨c, hc⟩ : ∃ c, c = joinOf Φ pt 0 0 := ⟨_, rfl⟩
  have two : ∀ {S : σ}, Outlook.Ok S → Φ {(2, S)} - alone Φ S = c := fun {S} hS => by
    have e := (JL hS).add 1 1 one_pos one_pos
    rw [(JL hS).one, one_add_one_eq_two] at e
    rw [hc]
    exact e
  have c0 : c ≠ 0 := two o1 ▸ (JL o1).two_ne_zero
  obtain ⟨ξ, hξdef⟩ : ∃ ξ, ξ = -(1 / c) := ⟨_, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [hξdef]
    exact neg_ne_zero.2 (one_div_ne_zero c0)
  -- one player
  have hW : ∀ {S : σ}, Outlook.Ok S → ∀ {w : ℝ}, 0 < w → Φ {(w, S)} - alone Φ S = levelL ξ w :=
    fun {S} hS {w} hw => by
      have e : Φ {(w, S)} - alone Φ S = (Φ {(2, S)} - alone Φ S) * Real.logb 2 w :=
        (JL hS).eq_log hw
      rw [e, two hS, levelL, hξdef, one_div_neg_eq_neg_one_div, neg_neg, one_div_one_div]
  have hone : ∀ {q : ℝ × σ}, 0 < q.1 → Outlook.Ok q.2 →
      Φ {q} = levelL ξ (q.1 * lowOf ξ (alone Φ q.2)) := fun {q} hq hS => by
    rw [levelL_mul ξ hq (lowOf_pos ξ _), levelL_lowOf hξ, ← hW hS hq, sub_add_cancel]
  refine ⟨ξ, hξ, fun m => ?_⟩
  induction m using Multiset.induction_on with
  | empty => exact fun hm => absurd rfl hm.ne_zero
  | cons q m ih =>
    intro hm
    have hq := hm.member q (Multiset.mem_cons_self _ _)
    rcases eq_or_ne m 0 with rfl | hne
    · rw [peoplePower, Multiset.map_cons, Multiset.map_zero, aggOf,
        show ∀ a : ℝ × ℝ, a ::ₘ (0 : Multiset (ℝ × ℝ)) = {a} from fun _ => rfl, aggLow_singleton]
      exact hone hq.1 hq.2
    · have hm' : IsPeople m := ⟨hne, fun r hr => hm.member r (Multiset.mem_cons_of_mem hr)⟩
      have hp := mul_pos hq.1 (lowOf_pos ξ (alone Φ q.2))
      have hp' : 0 < aggLow ξ (m.map fun q => (q.1, alone Φ q.2)) :=
        aggLow_pos ξ (fun e => hne (Multiset.map_eq_zero.1 e)) fun r hr => by
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hr
          exact (hm'.member p hp).1
      have e := people_add h.separable h.alike hpt (isPeople_one hq.1 hq.2) hm'
      rw [Multiset.singleton_add, ih hm', hone hq.1 hq.2] at e
      rw [e, peoplePower, peoplePower, aggOf, aggOf, Multiset.map_cons, aggLow_cons, ← hW o1 hp,
        ← hW o1 hp', ← hW o1 (add_pos hp hp')]
      exact ((JL o1).add _ _ hp hp').symm

end GoalFree

end SafeAgents
