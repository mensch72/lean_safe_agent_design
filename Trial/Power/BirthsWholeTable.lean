import Trial.Power.BirthsWholeLists

/-!
# Births and deaths over time, whole lives: verdicts on eight rules, and no axiom too many

`Trial/Power/BirthsWholeLists.lean` has three lists of axioms, each of which leaves exactly one rule
on who is counted. Here eight rules are compared; in each the humans who are named count in full,
and the others not at all. "+" says that the axiom holds, "−" that it fails (`who_table`):

| Who counts | reach | absent | unborn | death | own values |
|---|---|---|---|---|---|
| everybody | + | − | − | + | + |
| who lives there | + | + | − | − | + |
| who lives now | + | + | + | + | − |
| who lives in some situation | − | − | − | + | + |
| who lives in every situation | − | + | + | − | + |
| who lives now, or in no situation at all | − | − | + | + | − |
| who lives now or there | + | + | − | + | − |
| who lives now and there | + | + | + | − | − |

So **no axiom of the three lists can be left out** (`whole_needed`): for each there is a rule that
meets the two others and not this one. For instance the first list needs *reach*, because the rule
of the fourth line, `countEver`, tells the dead from those who never live.

Every rule of this kind is a rule on who is counted as in `Trial/Power/BirthsTime.lean`
(`wholeFrom_who`); the first four lines are `countAll`, `countThere`, `countNow` and `countEver`
there. No rule is chosen.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

/-- who lives in some situation counts. -/
def whoEver : Who := fun _ _ _ a => ∃ x, a x

/-- who lives in every situation counts. -/
def whoAlways : Who := fun _ _ _ a => ∀ x, a x

/-- who lives now, or in no situation at all, counts. -/
def whoNowOrNever : Who := fun _ s _ a => a s ∨ ∀ x, ¬ a x

/-- who lives now or there counts. -/
def whoNowOrThere : Who := fun _ s u a => a s ∨ a u

/-- who lives now and there counts. -/
def whoNowAndThere : Who := fun _ s u a => a s ∧ a u

/-! ### The rules of `BirthsTime.lean` -/

/-- **The metric of a rule is long-term powerlessness with those counted who are to count.**

* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `F`, `p`, `Φ`, `w`: the course of events, the parameters, the metric and the rule (implicit)
* `h`: the metric has the weights of the rule
* `m`, `hm`: the population (`m` implicit)
* `s`, `u`: the situation of the evaluation, and the one whose value is asked for

The result is the equation; for `whoAll`, `whoThere`, `whoNow` and `whoEver` the rule on the right
is `countAll`, `countThere`, `countNow` and `countEver`. -/
theorem wholeFrom_who {S : Type} [Nontrivial S] {F : Flow S} {p : LongPar} {Φ : WholePower}
    {w : Who} (h : HasWholeWeights p.ξ (ofWho w) Φ) {m : Population (Life S)} (hm : Populated m)
    (s u : S) : wholeFrom F p Φ m s u =
      lowFrom F p (fun S l s u => w S s u l.alive) m s u := by
  classical
  have hx : (fun x => lowOf p.η (Φ S s x (wholeGroup m x))) =
      present p (fun S l s u => w S s u l.alive) m s := funext fun x => by
    have hg := hm.whole x
    have e : counted p (fun S l s u => w S s u l.alive) m s x =
        kindLow p.ξ (ofWho w S s x) (wholeGroup m x) := by
      rw [counted, kindLow, wholeGroup, Multiset.map_map]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
      show _ = q.1 * (if w S s x q.2.alive then (1 : ℝ) else 0) * lowOf p.ξ (q.2.power x)
      split_ifs
      · rw [mul_one]
      · rw [mul_zero, zero_mul]
    rw [(h S s x).eq _ hg, present, e,
      lowOf_levelL_rpow _ _ (kindLow_pos _ (h S s x).nonneg (h S s x).one hg)]
  exact congrFun (congrArg (longLow F p) hx) u

/-- the first four rules of the table are those of `BirthsTime.lean`. -/
theorem who_rules :
    ((fun S l s u => whoAll S s u l.alive : CountRule) = countAll) ∧
    ((fun S l s u => whoThere S s u l.alive : CountRule) = countThere) ∧
    ((fun S l s u => whoNow S s u l.alive : CountRule) = countNow) ∧
    ((fun S l s u => whoEver S s u l.alive : CountRule) = countEver) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### The verdicts -/

/-- **The verdicts on a rule**: which of the five axioms over time its metric meets.

* `p`: the parameters
* `w`: who counts
* `r`, `a`, `b`, `d`, `o`: whether the metric meets *reach*, *absent*, *unborn*, *death* and *own
  values*

The result is a proposition, the conjunction of five equivalences. -/
def Verdicts (p : LongPar) (w : Who) (r a b d o : Prop) : Prop :=
  (AxiomWholeReach p (wholePower p.ξ (ofWho w)) ↔ r) ∧
  (AxiomWholeAbsent p (wholePower p.ξ (ofWho w)) ↔ a) ∧
  (AxiomWholeUnborn p (wholePower p.ξ (ofWho w)) ↔ b) ∧
  (AxiomWholeDeathNow p (wholePower p.ξ (ofWho w)) ↔ d) ∧
  (AxiomWholeOwn p (wholePower p.ξ (ofWho w)) ↔ o)

/-- in all eight rules those who always live count, so each is a metric that meets the axioms at one
moment.

* `p`: the parameters
* `w`: the rule

The result is the conjunction over the rules. -/
theorem who_axioms (p : LongPar) :
    ∀ w ∈ [whoAll, whoThere, whoNow, whoEver, whoAlways, whoNowOrNever, whoNowOrThere,
      whoNowAndThere], HasWholeWeights p.ξ (ofWho w) (wholePower p.ξ (ofWho w)) ∧
        WholeAxioms p.ξ (wholePower p.ξ (ofWho w)) := by
  have key : ∀ w : Who, (∀ (S : Type) (s u : S), w S s u (everywhere S)) →
      HasWholeWeights p.ξ (ofWho w) (wholePower p.ξ (ofWho w)) ∧
        WholeAxioms p.ξ (wholePower p.ξ (ofWho w)) := fun w hw =>
    ⟨hasWholeWeights_who p.ξ hw, (wholeAxioms_iff p.ξ_pos).2 ⟨_, hasWholeWeights_who p.ξ hw⟩⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key _ fun _ _ _ => trivial
  · exact key _ fun _ _ _ => trivial
  · exact key _ fun _ _ _ => trivial
  · exact key _ fun _ s _ => ⟨s, trivial⟩
  · exact key _ fun _ _ _ _ => trivial
  · exact key _ fun _ _ _ => Or.inl trivial
  · exact key _ fun _ _ _ => Or.inl trivial
  · exact key _ fun _ _ _ => ⟨trivial, trivial⟩

/-- **The table**: the verdicts on the eight rules, in the order of the header.

* `p`: the parameters

The result is the conjunction over the rules. -/
theorem who_table (p : LongPar) :
    Verdicts p whoAll True False False True True ∧
    Verdicts p whoThere True True False False True ∧
    Verdicts p whoNow True True True True False ∧
    Verdicts p whoEver False False False True True ∧
    Verdicts p whoAlways False True True False True ∧
    Verdicts p whoNowOrNever False False True True False ∧
    Verdicts p whoNowOrThere True True False True False ∧
    Verdicts p whoNowAndThere True True True False False := by
  have h := fun w hw => who_iff (who_axioms p w hw).1
  -- the lives in the examples, with the two situations `true` and `false`
  let T : Bool → Prop := fun x => x = true
  let N : Bool → Prop := fun x => x = false
  let O : Bool → Prop := fun _ => False
  have t1 : T true := rfl
  have t0 : ¬ T false := Bool.false_ne_true
  have n1 : ¬ N true := fun e => Bool.false_ne_true e.symm
  have n0 : N false := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h whoAll (by simp)
    refine ⟨h1.trans (iff_true_intro ?_), h2.trans (iff_false_intro ?_),
      h3.trans (iff_false_intro ?_), h4.trans (iff_true_intro ?_), h5.trans (iff_true_intro ?_)⟩
    · exact fun _ _ _ _ _ _ _ _ => Iff.rfl
    · exact fun e => e Bool true true O id id trivial
    · exact fun e => e Bool true false N n1 ⟨false, n0⟩ trivial
    · exact fun _ _ _ _ _ _ => trivial
    · exact fun _ _ _ _ _ => Iff.rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h whoThere (by simp)
    refine ⟨h1.trans (iff_true_intro ?_), h2.trans (iff_true_intro ?_),
      h3.trans (iff_false_intro ?_), h4.trans (iff_false_intro ?_), h5.trans (iff_true_intro ?_)⟩
    · exact fun _ _ _ _ _ _ _ hu => hu
    · exact fun _ _ _ _ _ _ hu => hu
    · exact fun e => e Bool true false N n1 ⟨false, n0⟩ n0
    · exact fun e => t0 (e Bool true false T t1)
    · exact fun _ _ _ _ _ => Iff.rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h whoNow (by simp)
    refine ⟨h1.trans (iff_true_intro ?_), h2.trans (iff_true_intro ?_),
      h3.trans (iff_true_intro ?_), h4.trans (iff_true_intro ?_), h5.trans (iff_false_intro ?_)⟩
    · exact fun _ _ _ _ _ _ hs _ => hs
    · exact fun _ _ _ _ _ hs _ => hs
    · exact fun _ _ _ _ _ hs _ => hs
    · exact fun _ _ _ _ _ hs => hs
    · exact fun e => t0 ((e Bool true false T).1 t1)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h whoEver (by simp)
    refine ⟨h1.trans (iff_false_intro ?_), h2.trans (iff_false_intro ?_),
      h3.trans (iff_false_intro ?_), h4.trans (iff_true_intro ?_), h5.trans (iff_true_intro ?_)⟩
    · exact fun e => ((e Bool true true O N (iff_of_false id n1) (iff_of_false id n1)).2
        ⟨false, n0⟩).elim fun _ hx => hx
    · exact fun e => e Bool true true N n1 n1 ⟨false, n0⟩
    · exact fun e => e Bool true false N n1 ⟨false, n0⟩ ⟨false, n0⟩
    · exact fun _ _ s _ _ hs => ⟨s, hs⟩
    · exact fun _ _ _ _ _ => Iff.rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h whoAlways (by simp)
    refine ⟨h1.trans (iff_false_intro ?_), h2.trans (iff_true_intro ?_),
      h3.trans (iff_true_intro ?_), h4.trans (iff_false_intro ?_), h5.trans (iff_true_intro ?_)⟩
    · exact fun e => t0 ((e Bool true true (everywhere Bool) T (iff_of_true trivial t1)
        (iff_of_true trivial t1)).1 (fun _ => trivial) false)
    · exact fun _ _ s _ _ hs _ ha => hs (ha s)
    · exact fun _ _ s _ _ hs _ ha => hs (ha s)
    · exact fun e => t0 (e Bool true true T t1 false)
    · exact fun _ _ _ _ _ => Iff.rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h whoNowOrNever (by simp)
    refine ⟨h1.trans (iff_false_intro ?_), h2.trans (iff_false_intro ?_),
      h3.trans (iff_true_intro ?_), h4.trans (iff_true_intro ?_), h5.trans (iff_false_intro ?_)⟩
    · intro e
      rcases (e Bool true true O N (iff_of_false id n1) (iff_of_false id n1)).1
        (Or.inr fun _ => id) with hx | hx
      exacts [n1 hx, hx false n0]
    · exact fun e => e Bool true true O id id (Or.inr fun _ => id)
    · rintro _ _ _ _ _ hs ⟨x, hx⟩ (ha | ha)
      exacts [hs ha, ha x hx]
    · exact fun _ _ _ _ _ hs => Or.inl hs
    · intro e
      rcases (e Bool true false T).1 (Or.inl t1) with hx | hx
      exacts [t0 hx, hx true t1]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h whoNowOrThere (by simp)
    refine ⟨h1.trans (iff_true_intro ?_), h2.trans (iff_true_intro ?_),
      h3.trans (iff_false_intro ?_), h4.trans (iff_true_intro ?_), h5.trans (iff_false_intro ?_)⟩
    · exact fun _ _ _ _ _ _ hs hu => or_congr hs hu
    · exact fun _ _ _ _ _ hs hu ha => ha.elim hs hu
    · exact fun e => e Bool true false N n1 ⟨false, n0⟩ (Or.inr n0)
    · exact fun _ _ _ _ _ hs => Or.inl hs
    · exact fun e => ((e Bool true false T).1 (Or.inl t1)).elim t0 t0
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h whoNowAndThere (by simp)
    refine ⟨h1.trans (iff_true_intro ?_), h2.trans (iff_true_intro ?_),
      h3.trans (iff_true_intro ?_), h4.trans (iff_false_intro ?_), h5.trans (iff_false_intro ?_)⟩
    · exact fun _ _ _ _ _ _ hs hu => and_congr hs hu
    · exact fun _ _ _ _ _ hs _ ha => hs ha.1
    · exact fun _ _ _ _ _ hs _ ha => hs ha.1
    · exact fun e => t0 (e Bool true false T t1).2
    · exact fun e => n1 ((e Bool true false N).2 ⟨n0, n0⟩).1

/-- **No axiom of the three lists can be left out**: for each there is a metric that meets the
axioms at one moment and the two others of the list, and not this one.

* `p`: the parameters

The result is the conjunction over the nine cases: *reach*, *death* and *own values*; *reach*,
*absent* and *own values*; *absent*, *unborn* and *death*. -/
theorem whole_needed (p : LongPar) :
    (∃ Φ, WholeAxioms p.ξ Φ ∧ ¬ AxiomWholeReach p Φ ∧ AxiomWholeDeathNow p Φ ∧
      AxiomWholeOwn p Φ) ∧
    (∃ Φ, WholeAxioms p.ξ Φ ∧ AxiomWholeReach p Φ ∧ ¬ AxiomWholeDeathNow p Φ ∧
      AxiomWholeOwn p Φ) ∧
    (∃ Φ, WholeAxioms p.ξ Φ ∧ AxiomWholeReach p Φ ∧ AxiomWholeDeathNow p Φ ∧
      ¬ AxiomWholeOwn p Φ) ∧
    (∃ Φ, WholeAxioms p.ξ Φ ∧ ¬ AxiomWholeReach p Φ ∧ AxiomWholeAbsent p Φ ∧
      AxiomWholeOwn p Φ) ∧
    (∃ Φ, WholeAxioms p.ξ Φ ∧ AxiomWholeReach p Φ ∧ ¬ AxiomWholeAbsent p Φ ∧
      AxiomWholeOwn p Φ) ∧
    (∃ Φ, WholeAxioms p.ξ Φ ∧ AxiomWholeReach p Φ ∧ AxiomWholeAbsent p Φ ∧
      ¬ AxiomWholeOwn p Φ) ∧
    (∃ Φ, WholeAxioms p.ξ Φ ∧ ¬ AxiomWholeAbsent p Φ ∧ AxiomWholeUnborn p Φ ∧
      AxiomWholeDeathNow p Φ) ∧
    (∃ Φ, WholeAxioms p.ξ Φ ∧ AxiomWholeAbsent p Φ ∧ ¬ AxiomWholeUnborn p Φ ∧
      AxiomWholeDeathNow p Φ) ∧
    (∃ Φ, WholeAxioms p.ξ Φ ∧ AxiomWholeAbsent p Φ ∧ AxiomWholeUnborn p Φ ∧
      ¬ AxiomWholeDeathNow p Φ) := by
  have h := fun w hw => (who_axioms p w hw).2
  obtain ⟨a, t, n, e, l, nn, ot, nt⟩ := who_table p
  exact ⟨⟨_, h whoEver (by simp), e.1.1, e.2.2.2.1.2 trivial, e.2.2.2.2.2 trivial⟩,
    ⟨_, h whoThere (by simp), t.1.2 trivial, t.2.2.2.1.1, t.2.2.2.2.2 trivial⟩,
    ⟨_, h whoNow (by simp), n.1.2 trivial, n.2.2.2.1.2 trivial, n.2.2.2.2.1⟩,
    ⟨_, h whoAlways (by simp), l.1.1, l.2.1.2 trivial, l.2.2.2.2.2 trivial⟩,
    ⟨_, h whoAll (by simp), a.1.2 trivial, a.2.1.1, a.2.2.2.2.2 trivial⟩,
    ⟨_, h whoNow (by simp), n.1.2 trivial, n.2.1.2 trivial, n.2.2.2.2.1⟩,
    ⟨_, h whoNowOrNever (by simp), nn.2.1.1, nn.2.2.1.2 trivial, nn.2.2.2.1.2 trivial⟩,
    ⟨_, h whoNowOrThere (by simp), ot.2.1.2 trivial, ot.2.2.1.1, ot.2.2.2.1.2 trivial⟩,
    ⟨_, h whoNowAndThere (by simp), nt.2.1.2 trivial, nt.2.2.1.2 trivial, nt.2.2.2.1.1⟩⟩

end Births

end SafeAgents
