import Trial.Power.BirthsAny

/-!
# Births and deaths over time: the lists, for any metric of one moment

This file draws the conclusions from `Trial/Power/BirthsAny.lean`, where each of the three demands
on births and deaths over time is an identity at one moment. For every metric in which a common gain
counts in full:

* `any_all_iff`: *death* and *own values* hold exactly if everybody counts, as at one moment;
* `any_there_iff`: *absent* and *own values* hold exactly if those count who live where the powers
  are put together;
* `any_now_iff`: *absent* and *death* hold exactly if those count who live at the evaluation;
* `any_not_three`: no metric meets all three.

How the powers of those who are counted are put together is a separate question, which axioms on
groups in which everybody lives all the time answer:

* `counted_divided_iff`: with (P1), (P3), (P4) and (P2) for equal numbers it is the sum over those
  who are counted, divided by some function of their number;
* `counted_mean_iff`: with "a group of equals has their power" in addition, it is the mean over
  those who are counted. `mean_over_time` states the three lists for the mean.

**A weaker demand** than own values, that the earlier and the later robot rank alike, is the topic
of `Trial/Power/BirthsAnyOrder.lean`; it still contradicts the other two.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {Φ : SeenPower}

/-! ### Two of the three demands -/

/-- **An earlier death changes nothing, and own values suffice: everybody counts**, at every place
and seen from every evaluation, in the way of the metric of one moment.

* `p`: the parameters over time
* `Φ`, `hG`: the power of a group, in which a common gain counts in full (`Φ` implicit)

The result is the equivalence. -/
theorem any_all_iff (p : LongPar) (hG : CommonGain (true, true) Φ) :
    AxiomSeenDeathSame p Φ ∧ AxiomSeenOwn p Φ ↔ CountsOnly (true, true) everybody Φ := by
  rw [death_moment, own_moment p hG, countsOnly_iff rfl]
  constructor
  · rintro ⟨hd, ho⟩ k
    refine ⟨fun _ => ?_, fun h => absurd h.symm Bool.false_ne_true⟩
    obtain ⟨a, b⟩ := k
    cases a <;> cases b
    · exact (hd false).trans (ho true)
    · exact ho true
    · exact hd true
    · exact fun _ _ _ _ _ _ => rfl
  · intro h
    exact ⟨fun a => ((h (a, false)).1 rfl).trans ((h (a, true)).1 rfl).symm,
      fun b => ((h (false, b)).1 rfl).trans ((h (true, b)).1 rfl).symm⟩

/-- **Who never lives again changes nothing, and own values suffice: who lives there counts**, in
the way of the metric of one moment.

* `p`: the parameters over time
* `Φ`, `hG`: the power of a group, in which a common gain counts in full (`Φ` implicit)

The result is the equivalence. -/
theorem any_there_iff (p : LongPar) (hG : CommonGain (true, true) Φ) :
    AxiomSeenAbsent p Φ ∧ AxiomSeenOwn p Φ ↔ CountsOnly (true, true) livesThere Φ := by
  rw [absent_moment, own_moment p hG, countsOnly_iff rfl]
  constructor
  · rintro ⟨ha, ho⟩ k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b
    · exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => ha⟩
    · exact ⟨fun _ => ho true, fun h => absurd h.symm Bool.false_ne_true⟩
    · exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => (ho false).symm.not ha⟩
    · exact ⟨fun _ _ _ _ _ _ _ => rfl, fun h => absurd h.symm Bool.false_ne_true⟩
  · intro h
    have h0 := (h (false, false)).2 rfl
    refine ⟨h0, fun b => ?_⟩
    cases b
    · exact fun ω x g hω hx hg =>
        (h0 ω x g hω hx hg).trans ((h (true, false)).2 rfl ω x g hω hx hg).symm
    · exact (h (false, true)).1 rfl

/-- **Who never lives again changes nothing, and neither does an earlier death: who lives now
counts**, at all later places, in the way of the metric of one moment.

* `p`: the parameters over time
* `Φ`: the power of a group

The result is the equivalence. Here nothing is assumed on the metric. -/
theorem any_now_iff (p : LongPar) (Φ : SeenPower) :
    AxiomSeenAbsent p Φ ∧ AxiomSeenDeathSame p Φ ↔ CountsOnly (true, true) livesNow Φ := by
  rw [absent_moment, death_moment, countsOnly_iff rfl]
  constructor
  · rintro ⟨ha, hd⟩ k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b
    · exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => ha⟩
    · exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => (hd false).symm.not ha⟩
    · exact ⟨fun _ => hd true, fun h => absurd h.symm Bool.false_ne_true⟩
    · exact ⟨fun _ _ _ _ _ _ _ => rfl, fun h => absurd h.symm Bool.false_ne_true⟩
  · intro h
    have h0 := (h (false, false)).2 rfl
    refine ⟨h0, fun a => ?_⟩
    cases a
    · exact fun ω x g hω hx hg =>
        (h0 ω x g hω hx hg).trans ((h (false, true)).2 rfl ω x g hω hx hg).symm
    · exact (h (true, false)).1 rfl

/-- **The three demands contradict each other**, however the powers of a group are put together, if
only a common gain counts in full.

* `p`: the parameters over time
* `Φ`, `hG`: the power of a group, in which a common gain counts in full (`Φ` implicit)

The result is that not all three hold: together they let every further player change nothing, and
then two groups of one human each have the same power, although one human has more than the other.
-/
theorem any_not_three (p : LongPar) (hG : CommonGain (true, true) Φ) :
    ¬ (AxiomSeenAbsent p Φ ∧ AxiomSeenDeathSame p Φ ∧ AxiomSeenOwn p Φ) := by
  rw [absent_moment, death_moment, own_moment p hG]
  rintro ⟨ha, hd, ho⟩
  exact not_countsNot hG ((ho true).symm.not ((hd false).symm.not ha))

/-! ### How the powers of those who are counted are put together -/

/-- a group whose members all live now and there, and its image at one moment.

* `Φ`: the power of a group (implicit)
* `w`, `hw`: which kinds count; who lives now and there does (`w` implicit)
* `f`: a metric of one moment (implicit)
* `h`: on every group with kinds the power is `f` of those who count
* `m`, `hm`: a group (`m` implicit)

The result is that the metric of one moment is `f`. -/
theorem atOnce_eq {w : SeenKind → Bool} (hw : w (true, true) = true) {f : Multiset (ℝ × ℝ) → ℝ}
    (h : ∀ g, IsKindGroup (true, true) g → Φ g = f (countedOf w g)) {m : Multiset (ℝ × ℝ)}
    (hm : IsProfile m) : atOnce (true, true) Φ m = f m := by
  rw [atOnce, h _ (isKindGroup_ofKind _ hm), countedOf_ofKind hw]

/-- **Who is counted, and how**: a list for the metric of one moment and a rule on who counts are
independent of each other.

* `w`, `hw`: which kinds count; who lives now and there does (`w` implicit)
* `Φ`: the power of a group
* `f`: a metric of one moment

The result is the equivalence: the metric of one moment is `f`, and only the kinds of `w` count,
exactly if the power of every group is `f` of those who count. -/
theorem counted_iff {w : SeenKind → Bool} (hw : w (true, true) = true) (Φ : SeenPower)
    (f : Multiset (ℝ × ℝ) → ℝ) :
    (∀ m, IsProfile m → atOnce (true, true) Φ m = f m) ∧ CountsOnly (true, true) w Φ ↔
      ∀ g, IsKindGroup (true, true) g → Φ g = f (countedOf w g) :=
  ⟨fun ⟨h1, h2⟩ g hg => (h2 g hg).trans (h1 _ (isProfile_countedOf hw hg)),
    fun h => ⟨fun _ hm => atOnce_eq hw h hm, fun g hg =>
      (h g hg).trans (atOnce_eq hw h (isProfile_countedOf hw hg)).symm⟩⟩

/-- the axioms on groups read only the values on groups.

* `f`, `f'`: two metrics of one moment (implicit)
* `h`: they agree on all groups

The result is that the list (P1), (P3), (P4), (P2) for equal numbers holds for the one exactly if it
holds for the other, and the same with "a group of equals has their power". -/
theorem lists_congr {f f' : Multiset (ℝ × ℝ) → ℝ} (h : ∀ m, IsProfile m → f m = f' m) :
    ((EqualNumbers f ∧ AxiomNoComp f) ↔ EqualNumbers f' ∧ AxiomNoComp f') ∧
    (((EqualNumbers f ∧ AxiomNoComp f) ∧ AxiomEquals f) ↔
      (EqualNumbers f' ∧ AxiomNoComp f') ∧ AxiomEquals f') := by
  have h1 : (EqualNumbers f ∧ AxiomNoComp f) ↔ EqualNumbers f' ∧ AxiomNoComp f' := by
    rw [numbers_iff, numbers_iff]
    exact exists_congr fun ξ => exists_congr fun u => and_congr_right fun _ =>
      and_congr_right fun _ => forall₂_congr fun m hm => by rw [h m hm]
  exact ⟨h1, and_congr h1 (forall₂_congr fun N x => forall₂_congr fun hN hx => by
    rw [h _ (isProfile_one hN hx)])⟩

/-- **The sum over those who are counted, divided by a function of their number.**

* `w`, `hw`: which kinds count; who lives now and there does (`w` implicit)
* `Φ`: the power of a group

The result is the equivalence: the axioms (P1), (P3), (P4) and (P2) for equal numbers, asked only
for groups in which everybody lives all the time, and the rule on who counts, hold exactly for
`−(1/ξ) log₂ (∑ ω 2^(−ξ x) / u(∑ ω))` with the sums over those who count. -/
theorem counted_divided_iff {w : SeenKind → Bool} (hw : w (true, true) = true) (Φ : SeenPower) :
    (EqualNumbers (atOnce (true, true) Φ) ∧ AxiomNoComp (atOnce (true, true) Φ)) ∧
      CountsOnly (true, true) w Φ ↔
      ∃ (ξ : ℝ) (u : ℝ → ℝ), 0 < ξ ∧ (∀ N, 0 < N → 0 < u N) ∧
        ∀ g, IsKindGroup (true, true) g → Φ g = dividedBy ξ u (countedOf w g) := by
  rw [numbers_iff]
  constructor
  · rintro ⟨⟨ξ, u, hξ, hu, h⟩, hc⟩
    exact ⟨ξ, u, hξ, hu, (counted_iff hw Φ _).1 ⟨h, hc⟩⟩
  · rintro ⟨ξ, u, hξ, hu, h⟩
    obtain ⟨h1, h2⟩ := (counted_iff hw Φ _).2 h
    exact ⟨⟨ξ, u, hξ, hu, h1⟩, h2⟩

/-- **The mean over those who are counted.**

* `w`, `hw`: which kinds count; who lives now and there does (`w` implicit)
* `Φ`: the power of a group

The result is the equivalence: the list for the mean at one moment (`mean_iff`), asked only for
groups in which everybody lives all the time, and the rule on who counts, hold exactly for
`−(1/ξ) log₂ (∑ ω 2^(−ξ x) / ∑ ω)` with the sums over those who count. -/
theorem counted_mean_iff {w : SeenKind → Bool} (hw : w (true, true) = true) (Φ : SeenPower) :
    ((EqualNumbers (atOnce (true, true) Φ) ∧ AxiomNoComp (atOnce (true, true) Φ)) ∧
      AxiomEquals (atOnce (true, true) Φ)) ∧
      CountsOnly (true, true) w Φ ↔ ∃ ξ, 0 < ξ ∧
        ∀ g, IsKindGroup (true, true) g → Φ g = meanOf ξ (countedOf w g) := by
  rw [mean_iff]
  constructor
  · rintro ⟨⟨ξ, hξ, h⟩, hc⟩
    exact ⟨ξ, hξ, (counted_iff hw Φ _).1 ⟨h, hc⟩⟩
  · rintro ⟨ξ, hξ, h⟩
    obtain ⟨h1, h2⟩ := (counted_iff hw Φ _).2 h
    exact ⟨⟨ξ, hξ, h1⟩, h2⟩

/-- in a metric that applies a mean to those who count, a common gain counts in full.

* `Φ`: the power of a group (implicit)
* `w`, `hw`: which kinds count; who lives now and there does (`w` implicit)
* `ξ`: the exponent (implicit)
* `h`: the power of every group is the mean over those who count

The result is `CommonGain`. -/
theorem commonGain_of_mean {w : SeenKind → Bool} (hw : w (true, true) = true) {ξ : ℝ}
    (h : ∀ g, IsKindGroup (true, true) g → Φ g = meanOf ξ (countedOf w g)) :
    CommonGain (true, true) Φ :=
  fun c g hc hg => by
    have e : countedOf w (raiseAll c g) = raise c (countedOf w g) := by
      rw [countedOf, raiseAll, countedOf, raise, Multiset.filter_map, Multiset.map_map,
        Multiset.map_map]
      rfl
    have hp := isProfile_countedOf hw hg
    rw [h _ (isKindGroup_raiseAll hc hg), h g hg, e]
    exact (isMean_meanOf ξ).raise c _ hp.ne_zero hp.allPos

/-- **The list for the mean at one moment, and two of the three demands over time.**

* `Φ`: the power of a group

The result is a proposition: a common gain counts in full; and on groups in which everybody lives
all the time, players can be split, a further player changes no comparison of groups of the same
number, no power of one makes up for the lack of others, and a group of equals has their power. -/
def MeanList (Φ : SeenPower) : Prop :=
  CommonGain (true, true) Φ ∧
    (EqualNumbers (atOnce (true, true) Φ) ∧ AxiomNoComp (atOnce (true, true) Φ)) ∧
      AxiomEquals (atOnce (true, true) Φ)

/-- **The mean over time**: with the list for the mean at one moment, each two of the three demands
leave exactly the mean over everybody, over who lives there, or over who lives now; and all three
contradict each other.

* `p`: the parameters over time
* `Φ`: the power of a group

The result is the conjunction of the three equivalences and of the contradiction. -/
theorem mean_over_time (p : LongPar) (Φ : SeenPower) :
    (MeanList Φ ∧ AxiomSeenDeathSame p Φ ∧ AxiomSeenOwn p Φ ↔ ∃ ξ, 0 < ξ ∧
      ∀ g, IsKindGroup (true, true) g → Φ g = meanOf ξ (countedOf everybody g)) ∧
    (MeanList Φ ∧ AxiomSeenAbsent p Φ ∧ AxiomSeenOwn p Φ ↔ ∃ ξ, 0 < ξ ∧
      ∀ g, IsKindGroup (true, true) g → Φ g = meanOf ξ (countedOf livesThere g)) ∧
    (MeanList Φ ∧ AxiomSeenAbsent p Φ ∧ AxiomSeenDeathSame p Φ ↔ ∃ ξ, 0 < ξ ∧
      ∀ g, IsKindGroup (true, true) g → Φ g = meanOf ξ (countedOf livesNow g)) ∧
    ¬ (MeanList Φ ∧ AxiomSeenAbsent p Φ ∧ AxiomSeenDeathSame p Φ ∧ AxiomSeenOwn p Φ) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h => any_not_three p h.1.1 h.2⟩
  · rintro ⟨⟨hG, hl⟩, h⟩
    exact (counted_mean_iff rfl Φ).1 ⟨hl, (any_all_iff p hG).1 h⟩
  · rintro ⟨ξ, hξ, h⟩
    have hG := commonGain_of_mean (w := everybody) rfl h
    obtain ⟨hl, hc⟩ := (counted_mean_iff (w := everybody) rfl Φ).2 ⟨ξ, hξ, h⟩
    exact ⟨⟨hG, hl⟩, (any_all_iff p hG).2 hc⟩
  · rintro ⟨⟨hG, hl⟩, h⟩
    exact (counted_mean_iff rfl Φ).1 ⟨hl, (any_there_iff p hG).1 h⟩
  · rintro ⟨ξ, hξ, h⟩
    have hG := commonGain_of_mean (w := livesThere) rfl h
    obtain ⟨hl, hc⟩ := (counted_mean_iff (w := livesThere) rfl Φ).2 ⟨ξ, hξ, h⟩
    exact ⟨⟨hG, hl⟩, (any_there_iff p hG).2 hc⟩
  · rintro ⟨⟨-, hl⟩, h⟩
    exact (counted_mean_iff rfl Φ).1 ⟨hl, (any_now_iff p Φ).1 h⟩
  · rintro ⟨ξ, hξ, h⟩
    have hG := commonGain_of_mean (w := livesNow) rfl h
    obtain ⟨hl, hc⟩ := (counted_mean_iff (w := livesNow) rfl Φ).2 ⟨ξ, hξ, h⟩
    exact ⟨⟨hG, hl⟩, (any_now_iff p Φ).2 hc⟩

end Births

end SafeAgents
