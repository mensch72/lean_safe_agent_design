import Trial.Power.BirthsCriticalTimeDemands

/-!
# Births and deaths over time with a critical level: which rules the demands leave

`Trial/Power/BirthsCriticalTime.lean` ranks courses of events by long-term values with a term for
each human, and has three demands on the ranking, *absent*, *death* and *order*. As for powers
(`BirthsSeenLists.lean`), each two of them leave one rule on who counts, and all three contradict
each other. A rule is meant here as a ranking: other terms may lead to the same one
(`RanksAlike`, `ranksAlike_iff`). Who counts adds `2^(−ξ x) − j`, all others 0 (`countTerm`).

| Demands on the ranking | leave exactly | the level `j` | theorem |
|---|---|---|---|
| death, order | everybody counts | is not seen | `termAll_iff` |
| absent, order | who lives there counts | is seen, one open number | `termThere_iff` |
| absent, death | who lives now counts, at all later situations | is not seen | `termNow_iff` |
| absent, death, order | nothing | | `term_not_three` |

**So a critical level over time makes a difference only if those count who live where the sum is
taken.** Under the other two rules the number of those who count is the same for all courses of
events from a situation. With *absent* and *order* the level is not yet the one of the living: it is
`k + T(1,0,0)`, the amount `k` in the term of those who live at both moments plus what a human adds
who lives now and no longer there (`there_level`).

**Births and deaths are judged by the same level** (`there_verdict`): of two courses of events that
differ only in that a human with the power `x` lives at the end of one and not of the other, the one
without this human ranks at least as high exactly if `x ≤ c`, where `j = 2^(−ξ c)`. It makes no
difference whether the human would have died or not have been born. So no death is a gain exactly if
`c ≤ 0` (`there_noGain`), as at one moment.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {p : LongPar} {T T' : PersonTerm} {k k' : ℝ}

/-! ### Terms that rank alike -/

/-- **Two terms rank alike**: they compare each two courses of events from one situation, for one
population, in the same way.

* `p`: the parameters
* `T`, `T'`: the terms

The result is a proposition. -/
def RanksAlike (p : LongPar) (T T' : PersonTerm) : Prop :=
  ∀ (S : Type) (F F' : Flow S) (m : Population (Life S)) (s : S), Populated m →
    (termAt F p T m s ≤ termAt F' p T m s ↔ termAt F p T' m s ≤ termAt F' p T' m s)

/-- **What the ranking shows of the terms**: all but two amounts, one for those who live now and one
for those who do not.

* `p`, `T`, `T'`: the parameters and the terms (implicit)
* `k`, `k'`, `hT`, `hT'`: in both, who lives at both moments adds powerlessness, less an amount
  (`k`, `k'` implicit)

The result is the equivalence. -/
theorem ranksAlike_iff (hT : LevelTerm p.ξ k T) (hT' : LevelTerm p.ξ k' T') :
    RanksAlike p T T' ↔
      ∃ K : Bool → ℝ, ∀ a b x, 0 ≤ x → T (a, b) x = T' (a, b) x + K a := by
  constructor
  · intro h
    have key : ∀ a, ∃ K, ∀ b x, 0 ≤ x → T (a, b) x = T' (a, b) x + K := fun a => by
      refine exists_shift (k := k) (k' := k') p.ξ_pos fun b e x y N z z' hx hy hN hz hz' => ?_
      have h1 := h Four (toEnd true) (toEnd false) _ .now
        (populated_testPop false a b e hx hy hN hz hz').1
      obtain ⟨-, s1, s2⟩ := testPop_sum T false a b e x y N z z'
      obtain ⟨-, s1', s2'⟩ := testPop_sum T' false a b e x y N z z'
      rw [termAt, termAt, termAt, termAt, termFrom, termFrom, termFrom, termFrom,
        (toEnd_compare p _).1, (toEnd_compare p _).1, s1, s2, s1', s2', hT _ hz, hT _ hz',
        hT' _ hz, hT' _ hz'] at h1
      exact h1
    exact ⟨fun a => (key a).choose, fun a => (key a).choose_spec⟩
  · rintro ⟨K, h⟩ S F F' m s hm
    obtain ⟨C, hC⟩ := termFrom_shift p h hm.nonneg s
    rw [termAt, termAt, termAt, termAt, hC, hC, add_le_add_iff_right]

/-! ### The three rules -/

/-- **Who counts adds powerlessness, less an amount**; all others add nothing.

* `ξ`: the exponent
* `j`: the amount: `2^(−ξ c)` for a critical level `c`, and 0 without a level
* `w`: who counts

The result is a term for each kind. -/
noncomputable def countTerm (ξ j : ℝ) (w : SeenKind → Bool) : PersonTerm :=
  fun q x => if w q = true then lowOf ξ x - j else 0

/-- who lives at both moments counts under a rule.

* `ξ`, `j`: the exponent and the amount
* `w`, `hw`: who counts; who lives at both moments does (`w` implicit)

The result is the condition on the terms. -/
theorem levelTerm_countTerm (ξ j : ℝ) {w : SeenKind → Bool} (hw : w (true, true) = true) :
    LevelTerm ξ j (countTerm ξ j w) := fun _ _ => ite_eq_left hw

/-- **Death and order leave: everybody counts**, and the level is not seen.

* `p`, `T`: the parameters and the terms (implicit)
* `k`, `hT`: who lives at both moments adds powerlessness, less `k` (`k` implicit)
* `j`: any amount

The result is the equivalence, for every `j`. -/
theorem termAll_iff (hT : LevelTerm p.ξ k T) (j : ℝ) :
    AxiomTermDeath p T ∧ AxiomTermOrder p T ↔
      RanksAlike p T (countTerm p.ξ j everybody) := by
  rw [termDeath_iff, termOrder_iff hT, ranksAlike_iff hT (levelTerm_countTerm p.ξ j rfl)]
  have hc : ∀ q x, countTerm p.ξ j everybody q x = lowOf p.ξ x - j := fun _ _ => ite_eq_left rfl
  constructor
  · rintro ⟨hd, K, ho⟩
    refine ⟨fun | true => j - k | false => K + (j - k), fun a b x hx => ?_⟩
    have hb : T (true, b) x = lowOf p.ξ x - k := by
      cases b
      exacts [(hd true x hx).trans (hT x hx), hT x hx]
    rw [hc]
    cases a
    · show _ = _ + (K + (j - k))
      rw [ho b x hx, hb]
      ring
    · show _ = _ + (j - k)
      rw [hb]
      ring
  · rintro ⟨K, h⟩
    refine ⟨fun a x hx => ?_, K false - K true, fun b x hx => ?_⟩
    · rw [h a false x hx, h a true x hx, hc, hc]
    · rw [h false b x hx, h true b x hx, hc, hc]
      ring

/-- **Absent and death leave: who lives now counts**, at all later situations, and the level is not
seen.

* `p`, `T`: the parameters and the terms (implicit)
* `k`, `hT`: who lives at both moments adds powerlessness, less `k` (`k` implicit)
* `j`: any amount

The result is the equivalence, for every `j`. -/
theorem termNow_iff (hT : LevelTerm p.ξ k T) (j : ℝ) :
    AxiomTermAbsent p T ∧ AxiomTermDeath p T ↔ RanksAlike p T (countTerm p.ξ j livesNow) := by
  rw [termAbsent_iff, termDeath_iff, ranksAlike_iff hT (levelTerm_countTerm p.ξ j rfl)]
  have h1 : ∀ b x, countTerm p.ξ j livesNow (true, b) x = lowOf p.ξ x - j :=
    fun _ _ => ite_eq_left rfl
  have h0 : ∀ b x, countTerm p.ξ j livesNow (false, b) x = 0 :=
    fun _ _ => ite_eq_right Bool.false_ne_true
  constructor
  · rintro ⟨ha, hd⟩
    refine ⟨fun | true => j - k | false => T (false, false) 0, fun a b x hx => ?_⟩
    have hb : T (a, b) x = T (a, true) x := by
      cases b
      exacts [hd a x hx, rfl]
    rw [hb]
    cases a
    · show _ = _ + T (false, false) 0
      rw [h0, ← hd false x hx, ha x hx, zero_add]
    · show _ = _ + (j - k)
      rw [h1, hT x hx]
      ring
  · rintro ⟨K, h⟩
    refine ⟨fun x hx => ?_, fun a x hx => ?_⟩
    · rw [h false false x hx, h false false 0 le_rfl, h0, h0]
    · rw [h a false x hx, h a true x hx]
      cases a
      · rw [h0, h0]
      · rw [h1, h1]

/-- the ranking shows the level of the rule that counts those who live there.

* `p`: the parameters (implicit)
* `T`, `k`, `hT`: the terms; who lives at both moments adds powerlessness, less `k` (`T`, `k`
  implicit)
* `j`, `h`: the terms rank like this rule with the amount `j` (`j` implicit)

The result is that `j` is the amount `k` plus what a human adds who lives now and no longer
there. -/
theorem there_level (hT : LevelTerm p.ξ k T) {j : ℝ}
    (h : RanksAlike p T (countTerm p.ξ j livesThere)) : j = k + T (true, false) 0 := by
  obtain ⟨K, h⟩ := (ranksAlike_iff hT (levelTerm_countTerm p.ξ j rfl)).1 h
  have e1 := h true true 0 le_rfl
  have e0 := h true false 0 le_rfl
  rw [hT 0 le_rfl, levelTerm_countTerm p.ξ j (w := livesThere) rfl 0 le_rfl] at e1
  rw [show countTerm p.ξ j livesThere (true, false) 0 = 0 from ite_eq_right Bool.false_ne_true,
    zero_add] at e0
  linarith

/-- **Absent and order leave: who lives there counts**, with one level, which the ranking shows.

* `p`, `T`: the parameters and the terms (implicit)
* `k`, `hT`: who lives at both moments adds powerlessness, less `k` (`k` implicit)

The result is the equivalence, with exactly one amount `j`; `there_level` says which. -/
theorem termThere_iff (hT : LevelTerm p.ξ k T) :
    AxiomTermAbsent p T ∧ AxiomTermOrder p T ↔
      ∃! j, RanksAlike p T (countTerm p.ξ j livesThere) := by
  have h1 : ∀ j a x, countTerm p.ξ j livesThere (a, true) x = lowOf p.ξ x - j :=
    fun _ _ _ => ite_eq_left rfl
  have h0 : ∀ j a x, countTerm p.ξ j livesThere (a, false) x = 0 :=
    fun _ _ _ => ite_eq_right Bool.false_ne_true
  constructor
  · rintro ⟨ha, ho⟩
    refine ⟨k + T (true, false) 0, ?_, fun j h => there_level hT h⟩
    rw [termAbsent_iff] at ha
    obtain ⟨K, ho⟩ := (termOrder_iff hT).1 ho
    refine (ranksAlike_iff hT (levelTerm_countTerm p.ξ _ rfl)).2
      ⟨fun | true => T (true, false) 0 | false => K + T (true, false) 0, fun a b x hx => ?_⟩
    have hb : T (true, b) x = countTerm p.ξ (k + T (true, false) 0) livesThere (true, b) x +
        T (true, false) 0 := by
      cases b
      · rw [h0]
        linarith [ho false x hx, ho false 0 le_rfl, ha x hx]
      · rw [h1, hT x hx]
        ring
    cases a
    · show _ = _ + (K + T (true, false) 0)
      rw [ho b x hx, hb]
      cases b
      · rw [h0, h0]
        ring
      · rw [h1, h1]
        ring
    · exact hb
  · rintro ⟨j, h, -⟩
    obtain ⟨K, h⟩ := (ranksAlike_iff hT (levelTerm_countTerm p.ξ j rfl)).1 h
    refine ⟨termAbsent_iff.2 fun x hx => ?_,
      (termOrder_iff hT).2 ⟨K false - K true, fun b x hx => ?_⟩⟩
    · rw [h false false x hx, h false false 0 le_rfl, h0, h0]
    · rw [h false b x hx, h true b x hx]
      cases b
      · rw [h0, h0]
        ring
      · rw [h1, h1]
        ring

/-- **All three demands contradict each other**, as they do for powers.

* `p`, `T`: the parameters and the terms (implicit)
* `k`, `hT`: who lives at both moments adds powerlessness, less `k` (`k` implicit)

The result is that not all three hold: by the first two the term of those who do not live now does
not read their power, and by the third neither does the term of those who live at both moments. -/
theorem term_not_three (hT : LevelTerm p.ξ k T) :
    ¬ (AxiomTermAbsent p T ∧ AxiomTermDeath p T ∧ AxiomTermOrder p T) := by
  rintro ⟨ha, hd, ho⟩
  rw [termAbsent_iff] at ha
  rw [termDeath_iff] at hd
  obtain ⟨K, ho⟩ := (termOrder_iff hT).1 ho
  have hl := (lowOf_lt_iff p.ξ_pos (x := 0) (y := 1)).2 one_pos
  have e1 := ho true 1 zero_le_one
  have e0 := ho true 0 le_rfl
  rw [hT _ zero_le_one, ← hd false 1 zero_le_one, ha 1 zero_le_one] at e1
  rw [hT _ le_rfl, ← hd false 0 le_rfl] at e0
  linarith

/-! ### Births and deaths under the rules -/

/-- **A death, or a birth that does not come about**: two courses of events, and a human with the
power `x` who lives at the end of the second and not of the first; nothing else differs.

* `p`, `T`: the parameters and the terms (implicit)
* `a`: whether the human lives at first; if so, it dies on the way to the first end, and else it is
  born on the way to the second end
* `x`, `N`, `z`: the human's power, and the number and the power of the others

The result is that the two compare as the term of who does not live there and the term of who does;
first whether the course of events without the human ranks at least as high, then the converse. -/
theorem lives_verdict (a : Bool) (x N z : ℝ) :
    (termAt (toEnd true) p T (testPop a a false true x x N z z) .now ≤
        termAt (toEnd false) p T (testPop a a false true x x N z z) .now ↔
      T (a, false) x ≤ T (a, true) x) ∧
    (termAt (toEnd false) p T (testPop a a false true x x N z z) .now ≤
        termAt (toEnd true) p T (testPop a a false true x x N z z) .now ↔
      T (a, true) x ≤ T (a, false) x) := by
  obtain ⟨-, s1, s2⟩ := testPop_sum T a a false true x x N z z
  rw [termAt, termAt, termFrom, termFrom, (toEnd_compare p _).1, (toEnd_compare p _).2, s1, s2,
    add_le_add_iff_right, add_le_add_iff_right]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **With a critical level `c`, a death and a birth that does not come about are judged by it**, if
those count who live where the sum is taken.

* `p`, `T`: the parameters and the terms (implicit)
* `k`, `hT`: who lives at both moments adds powerlessness, less `k` (`k` implicit)
* `c`, `h`: the terms rank like the rule with the level `c` (`c` implicit)
* `a`, `x`, `hx`, `N`, `z`: as in `lives_verdict`; the power is not negative (`x` implicit)

The result is that the course of events without the human ranks at least as high exactly if the
power is not above the level, and the one with the human exactly if it is not below. -/
theorem there_verdict (hT : LevelTerm p.ξ k T) {c : ℝ}
    (h : RanksAlike p T (countTerm p.ξ (lowOf p.ξ c) livesThere)) (a : Bool) {x : ℝ} (hx : 0 ≤ x)
    (N z : ℝ) :
    (termAt (toEnd true) p T (testPop a a false true x x N z z) .now ≤
        termAt (toEnd false) p T (testPop a a false true x x N z z) .now ↔ x ≤ c) ∧
    (termAt (toEnd false) p T (testPop a a false true x x N z z) .now ≤
        termAt (toEnd true) p T (testPop a a false true x x N z z) .now ↔ c ≤ x) := by
  obtain ⟨K, h⟩ := (ranksAlike_iff hT (levelTerm_countTerm p.ξ _ rfl)).1 h
  rw [(lives_verdict a x N z).1, (lives_verdict a x N z).2, h a false x hx, h a true x hx,
    add_le_add_iff_right, add_le_add_iff_right,
    show countTerm p.ξ (lowOf p.ξ c) livesThere (a, false) x = 0 from
      ite_eq_right Bool.false_ne_true,
    show countTerm p.ξ (lowOf p.ξ c) livesThere (a, true) x = lowOf p.ξ x - lowOf p.ξ c from
      ite_eq_left rfl, sub_nonneg, sub_nonpos, lowOf_le_iff p.ξ_pos, lowOf_le_iff p.ξ_pos]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **No death is a gain, and no birth a loss, exactly if the level is not positive**, under the
rule that counts those who live where the sum is taken. At one moment it is the same
(`RanksBy.noGainDeath_iff`, `BirthsMomentTable.lean`).

* `p`, `T`: the parameters and the terms (implicit)
* `k`, `hT`: who lives at both moments adds powerlessness, less `k` (`k` implicit)
* `c`, `h`: the terms rank like the rule with the level `c` (`c` implicit)
* `a`, `N`, `z`: as in `lives_verdict`

The result is the equivalence, for the death (`a = true`) and for the birth (`a = false`). -/
theorem there_noGain (hT : LevelTerm p.ξ k T) {c : ℝ}
    (h : RanksAlike p T (countTerm p.ξ (lowOf p.ξ c) livesThere)) (a : Bool) (N z : ℝ) :
    (∀ x, 0 ≤ x → termAt (toEnd false) p T (testPop a a false true x x N z z) .now ≤
      termAt (toEnd true) p T (testPop a a false true x x N z z) .now) ↔ c ≤ 0 :=
  ⟨fun H => (there_verdict hT h a le_rfl N z).2.1 (H 0 le_rfl),
    fun hc _ hx => (there_verdict hT h a hx N z).2.2 (hc.trans hx)⟩

end Births

end SafeAgents
